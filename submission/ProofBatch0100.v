From Candidate Require Import ProofBatch0075 ProofBatch0034 ProofBatch0053 ProofBatch0069 ProofBatch0040 ProofBatch0074 ProofBatch0059 ProofBatch0044 ProofBatch0061 ProofBatch0062 ProofBatch0006 ProofBatch0000 ProofBatch0021 ProofBatch0002 ProofBatch0073 ProofBatch0067 ProofBatch0051 ProofBatch0056 ProofBatch0066 ProofBatch0057 ProofBatch0039 ProofBatch0010 ProofBatch0064 ProofBatch0060 ProofBatch0065 ProofBatch0096 ProofBatch0072 ProofBatch0054 ProofBatch0013 ProofBatch0099 ProofBatch0097 ProofBatch0087 ProofBatch0071 ProofBatch0038 ProofBatch0083 ProofBatch0094 ProofBatch0092 ProofBatch0089 ProofBatch0078 ProofBatch0030 ProofBatch0070 ProofBatch0082 ProofBatch0011 ProofBatch0031 ProofBatch0022 ProofBatch0001 ProofBatch0014 ProofBatch0076 ProofBatch0007 ProofBatch0004 ProofBatch0025 ProofBatch0023 ProofBatch0029 ProofBatch0091 ProofBatch0081 ProofBatch0080 ProofBatch0084 ProofBatch0090 ProofBatch0055 ProofBatch0035 ProofBatch0063 ProofBatch0012 ProofBatch0024 ProofBatch0037 ProofBatch0027 ProofBatch0003 ProofBatch0042 ProofBatch0058 ProofBatch0088 ProofBatch0043 ProofBatch0085 ProofBatch0068 ProofBatch0032 ProofBatch0095 ProofBatch0093 ProofBatch0052 ProofBatch0045 ProofBatch0036 ProofBatch0077 ProofBatch0048 ProofBatch0098.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.

Module Qz2480.
Import Qz1825 Qz1824 Qz1823 Qz44f.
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
Import Qzd65 Qz182c Qz1572 Qz181c Qz6aa Qz1787 Qz107e Qz8b7 Qz114d Qz116d Qz118d Qz114f Qz6a8 Qzd4 Qz3 Qz2b5 Qz1 Qzd62 Qz4a Qzd5e Qz18 Qz1765 Qz143c Qzc0c Qzd5d Qzed2 Qz1845 Qz1395 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qzd5f Qz181a Qz6a5 Qz140e Qz159 Qzc06 Qz129f Qzd60 Qz8c5 Qzebc Qz10e4.
Open Scope N_scope.
Local Abbreviation setter := (function_body guestFn_htab_set).
Local Opaque guest_table evaluate.

(* Transaction writers can read a scratch key as well as a resident one.
   Keep the same protected segments on both insertion paths. *)
Definition query_tx_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\read_query hp r key.
Lemma query_tx_key_at {F}(s:state 64 F)dst key hp r:
query_tx_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\read_query hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.

Theorem query_tx_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->query_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Tin Supported D ArgD Key Val Run.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(query_tx_key_at s dst key hp target Supported Ptr ltac:(congruence) Rt)as(Rq & J).
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(read_group_insert s t hp owns target (front++tail) key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Ready & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,(pre++replace_arrays target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++replace_arrays target arrays::post))++warm=front++replace_arrays target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem query_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->query_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(query_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(query_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(read_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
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
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows freshNew).
{ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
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
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem beacon_query_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
query_tx_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Spec Mut Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(query_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O) M Pair Spec Mut Target Slot T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
End Qz2480.

Module Qz2481.
Import Qz1572.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz662 Qz3 Qz1 Qz1832 Qz1830 Qz18 Qz143c Qz1379 Qze97 Qz670 Qzc08 Qzd5f Qz159 Qzc06 Qzebc Qz4f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem payment_ordered_insertion {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(read_query hp dst key \/((forall x,query_words key(table_bytes dst)x ->exists b len,other_segments owns(pre++post)b len /\contained_word b len x) /\
w2n key+table_bytes dst<=dimword 64)) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
truncate_row t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct Query as[Resident|(Query & Fit)];
[pose proof(read_group_insert s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Resident H Al Max M T K V Run)as Step
|pose proof(insert_linked_row_with_reusable_peers s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as Step];
destruct Step as(top & arrays & P & A & Span & Origin & New & Rows & Frame);
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame))))));
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz2481.

Module Qz2482.
Import Qz2480.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz662 Qz6aa Qzd4 Qzef0 Qz3 Qz1 Qz4a Qz1842 Qz18 Qzc0c Qzed2 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qzd60 Qz8c5 Qzeed Qzebc Qz22e7 Qzd6f.
Import Qz2481 Qz1839.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma payment_resident_query {F}(s:state 64 F) tab key:
resident_tx_key s tab key ->query_tx_key s tab key.
Proof.
intros(h & r & H & A & R & Q);exists h,r;exact(conj H(conj A(conj R(or_intror Q)))).
Qed.

Theorem payment_runtime_set_by {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(query_tx_key s tab key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a))) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links BlockOnly Member Slot M T K V KeyInput Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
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
destruct(payment_ordered_insertion s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(destruct KeyInput as[Res|(Fit & Query)];
[left;exact(proj2(query_tx_key_at s tab key hp item Res H ltac:(congruence) (proj1 Live)))
|right;rewrite Size;split;[|exact Fit];intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]])
H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(replace_arrays item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];
apply(widen_truncate_row t hp stop r ltac:(lia));apply(truncate_row_segments s t hp r Tr Dom Byte);
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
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

Theorem payment_runtime_set {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros R B T W Eq InRow Cell M Tab K V Fit Query Run.
exact(payment_runtime_set_by s t bs tx msg fence first extra in_block row tab key value ret R B T W Eq InRow Cell M Tab K V (or_intror(conj Fit Query)) Run).
Qed.
End Qz2482.

Module Qz2483.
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
Import Qz182f Qz107e Qz3 Qz2b5 Qz1 Qz156b Qz1569 Qz1321 Qz18 Qze9a Qze9f Qze97 Qz5 Qz670 Qz10bf Qzc08 Qzf79 Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* The inner row is disjoint from the lookup layout. Its numerical
   order relative to the message is irrelevant to table reservations. *)
Theorem pop_inner_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) \/
exists value,has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros M (hp & old & fresh & warm & Layen) Ext Ir T K Run0.
destruct(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir hp old fresh warm Layen)
as(Rs & Apart).
pose proof Layen as(Hen & Al & Lim & _).
destruct Run0 as[Run|(value & V & Run)].
- pose proof(runtime_delete_writes s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al (conj(N.le_refl _)Lim) _ _ D B LK);apply Keys;cbn;tauto.
- destruct(setter_layout_globals s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(separated_row_set_word s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto.
Qed.
End Qz2483.

Module Qz2484.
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
Import Qzd65 Qz22e9 Qz1833 Qz184b Qz1837 Qz1839 Qz8b7 Qzd4 Qz1 Qz156b Qz1684 Qzdcb Qz1ba Qz1321 Qz18 Qz1683 Qz54 Qz247d Qz2348 Qz247e Qz247f Qz2482 Qz1550 Qzf0d Qz5 Qzc08 Qz159 Qz22e7.
Import Qz3 Qzeff Qz11ab Qze9a Qze9f Qz670 Qz2b5 Qz64c.
Import Qz182f Qz183a Qz2483 Qzd52.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem payment_journal_iteration {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->caller_table_links w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->(caller_table_links u /\epilogue_protected w u) /\
preserves_reservations w u bs tx msg fence first /\group_pass w u log.
Proof.
intros builder Mw Links LiveW Guard Nz B.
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
pose proof Lay as(H & Al & Lim & _).
assert(Floor:pointer_floor(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q & Iq & <-).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low & _) & _).
change(0+96<=w2n(table_address q));unfold sourceBase in Low;lia. }
pose proof(selected_undo_target w bs pl rows n bo arr tx log buf buf buf msg fence first 0 (n2w 0) (n2w 0) address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _) FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal (@memaddrs _ _) FrEn).
assert(Byte:be en=be w)by exact(f_equal (@be _ _) FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Old:runtime_tables_owning w bs tx msg fence first owns)by(exists h,os,fs,ws;exact Lay).
assert(R:runtime_tables_owning en bs tx msg fence first owns).
{ exists h,os,fs,ws;exact(runtime_lookup_layout_frame w en bs pl rows n bo arr tx log builder msg fence first h h os fs ws
Lay P Al (conj(N.le_refl _)Lim) Bs Ts Dom Byte ltac:(intros;now rewrite Mem)). }
assert(ExtEn:inner_extended en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top & Alt & Max & _).
assert(Eq:top=h)by(unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm (runtime_lookup_layout_frame en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al (conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G & Ne).
exact(conj(group_data w en _ _ _ Mem Dom Byte G)Ne). }
assert(Ln:caller_table_links en).
{ refine(payment_runtime_frame w en bs tx msg fence first owns h h Old _ Links).
constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem]. }
assert(Bown:owns bs 80)by(left;left;left;auto).
assert(Town:owns tx 72)by(left;right;auto).
split.
2:{
assert(Update:evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
destruct Target as(h0 & rr & Hh & Addr & Row & Zone & Which).
assert(h0=h)by(unfold heap_ptr_at in Hh,P;rewrite Hh in P;now injection P);subst h0.
split.
- refine(preserve_reservations_trans w en u _ _ _ _ _ (preserve_reservations_count w en _ _ _ _ _ count FrEn)
(preserve_reservations_trans en fin u _ _ _ _ _ _ (preserve_reservations_frame fin u _ _ _ _ _ FrU))).
destruct Which as[(off & Ioff & Slot)|(Reg & _)].
+ destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq);rewrite <-Eq in Slot.
destruct Update as[Del|(v & V & SetRun)].
* exact(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men R Tin Slot (ex_intro _ h(ex_intro _ rr(conj P(conj Addr Row)))) T Del).
* exact(set_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab key v rv
Men R Tin Slot (ex_intro _ h(ex_intro _ rr(conj P(conj Addr(conj Row Zone))))) T K V SetRun).
+ destruct(Cv tab Reg)as(r0 & Ir & E).
exact(pop_inner_reservations en fin bs pl rows n bo arr tx log builder msg fence first Lw r0 key rv
Men R ExtEn Ir ltac:(now rewrite E) K Update).
- apply(pass_end w fin u log FrU).
intros b len extra Lo Size Fit Gr.
assert(Regs:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
destruct Old as(h1 & _ & _ & _ & P1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in P1;rewrite H in P1;injection P1 as <-.
destruct(Bounds _ _ Regs)as(Lg & _ & Bound).
exact(journal_group_step w en fin log b len extra tab count h rr key rv Gr Lo Size (Fit h H)
Lg Bound Count CapW Lt Tab FrEn Men P Addr Row Zone T K Update). }
split.
2:{
refine(epilogue_trans w fin u _ (epilogue_frame fin u FrU)).
apply(epilogue_trans w en fin).
- refine(epilogue_trans w (set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) en _ (epilogue_frame _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low (p & Ptr0 & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Ptr0. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h0 & rr & Hh & Addr & Row & _).
assert(h0=h)by(unfold heap_ptr_at in Hh,P;rewrite Hh in P;now injection P);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low (p & Ptr0 & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;auto)(proj1 Men) Eval);exact Ptr0.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(setter_keeps_frontier low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(runtime_delete_writes en fin rr h rv (proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(row_segments_below en h rr c len Row Seg);unfold contained_word in C;lia.
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
exact(reusable_set_high en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval). }
apply(caller_table_links_frame fin u FrU).
destruct Target as(h0 & row & Hp & Addr & Row & Zone & [(off & Ioff & Slot)|(Reg & _)]).
- destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
rewrite <-Eq in Slot.
destruct Branch as[(_ & Ev)|(_ & Ev & Value)].
+ exact(payment_runtime_delete en fin bs tx msg fence first owns spec tab rv R Bown Town Ln Tin Slot Men T Ev).
+ assert(V:has_word en(strlit "value")old)by(unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0).
exact(payment_runtime_set_by en fin bs tx msg fence first owns false spec tab key old rv R Bown Town Ln
ltac:(intro Bad;discriminate Bad) Tin Slot Men T K V
(or_introl(payment_resident_query en tab key (resident_from_undo en tab key (ex_intro _ h0(ex_intro _ row(conj Hp(conj Addr(conj Row Zone)))))))) Ev).
- destruct(Cv tab Reg)as(r & Ir & E).
assert(Arg:has_word en(strlit "t")(table_address r))by(now rewrite E).
destruct Branch as[(_ & Ev)|(_ & Ev & Value)].
+ pose proof(inner_rollback_extended en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv true
ExtEn Ir R Men Arg K ltac:(intro Bad;discriminate Bad) Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & Bf & _).
apply(payment_peer_links en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(payment_peer_write en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men (or_intror eq_refl) _ Ev).
exists Lw,r;split;[exact ExtEn|split;[exact Ir|split;[exact Arg|intro Bad;discriminate Bad]]].
+ assert(V:has_word en(strlit "value")old)by(unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0).
pose proof(inner_rollback_extended en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv false
ExtEn Ir R Men Arg K (fun _=>ex_intro _ old V) Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & Bf & _).
apply(payment_peer_links en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(payment_peer_write en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men (or_introl eq_refl) _ Ev).
exists Lw,r;exact(conj ExtEn(conj Ir(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
Qed.
End Qz2484.

Module Qz2485.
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
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e6f Qz167f Qz167d Qz1729 Qzd52 Qz5f3 Qz1ba Qz18 Qz2484 Qz5 Qz6a5 Qz22e7.
Import Qz184b Qz182f Qz1833 Qz54 Qz159 Qz11fb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem payment_restore_iterations {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
mapped last /\caller_table_links last /\epilogue_protected en last /\
preserves_reservations en last bs tx msg fence first /\group_pass en last log.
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
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(conj Links(conj(epilogue_frame _ _ eq_refl)(conj
(preserve_reservations_frame en en bs tx msg fence first eq_refl)(pass_frame en en log eq_refl))))).
- destruct IH as(Mw & Lw & Pw & Pass & Group).
pose proof(restore_head_live_p en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(payment_journal_iteration w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Lw Live Guard Nz B)as((Lu & Pu) & Move & Step).
refine(conj Lu(conj(epilogue_trans en w u Pw Pu)(conj
(preserve_reservations_trans en w u bs tx msg fence first Pass Move) _))).
intros b len extra Lo Size Fit Gr.
destruct(Group b len extra Lo Size Fit Gr)as(Gw & Keep).
assert(FitW:forall p,heap_ptr_at w p ->w2n b+len<=w2n p).
{ intros p P.
destruct Rt as(h0 & _ & _ & _ & Ptr & _ & Lim & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj Ptr(conj(N.le_refl _)Lim))))as(hw & Hw & Lhw & _).
unfold heap_ptr_at in P;rewrite P in Hw;injection Hw as <-.
specialize(Fit h0 Ptr);lia. }
destruct(Step b len extra Lo Size FitW Gw)as(Gu & Keep').
split;[exact Gu|intros a A;exact(eq_trans(Keep' a A)(Keep a A))].
Qed.

Theorem payment_restore_live {F}(en z:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor rv:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
evaluate(function_body guestFn_state_restore,en)=(Some(panSem.Return rv),z) ->caller_table_links z /\epilogue_protected en z.
Proof.
intros builder M Links Bounds Live Run.
destruct(restore_exit en z _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations en last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live W)as(_ & L & P & _).
exact(conj(caller_table_links_frame last (empty_locals last) eq_refl L)
(epilogue_trans en last _ P(epilogue_frame _ _ eq_refl))).
Qed.
End Qz2485.

Module Qz2486.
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
Import Qz1c09 Qz21ab Qz21aa Qz20f6 Qz1f47 Qz1f31 Qz1f4a Qz1981 Qzf0d Qzc08 Qz159.
Open Scope N_scope.
Import ListNotations.

Lemma allocated_packet_ranges {F}(s:state 64 F)bs tx msg fence first ev rec tail hp:
heap_ptr_at s hp ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
forall b len,packet_allocations s ev b len ->
w2n msg+176<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros Ptr (owns & R & Del) Log b len P.
assert(Bounds:forall X,runtime_tables_owning s bs tx msg fence first X ->X b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros X (h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) I.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact(Fit b len I). }
destruct P as[D|(l & c & Slot & Data & Size & Small & Low & ->)].
- destruct(Del ev rec (or_introl eq_refl) b len D)as(I & Above).
exact(conj Above(Bounds owns R I)).
- destruct(Log l b c Slot Data Size Small Low)as(Above & X & T & I).
exact(conj Above(Bounds X T I)).
Qed.

Lemma cache_carry_packet {F}(s t:state 64 F)bs pl tx msg fence first ev rec tail hp ws item next:
heap_ptr_at s hp ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
live_cache s ws item ->cache_locations pl bs msg item ->~parked_cache_overlap s ev msg ->
cache_carry hp item next ->live_cache t ws next ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
~parked_cache_overlap t ev msg.
Proof.
intros H Chain Log Old Loc Clear Carry New Back.
pose proof(allocated_packet_ranges s bs tx msg fence first ev rec tail hp H Chain Log)as Bounds.
pose proof Chain as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
assert(Away:apart_from(packet_allocations s ev)item).
{ intros b len c k P Seg.
pose proof(proj1(Bounds b len P))as Low.
destruct(Loc c k Seg)as[(_ & End)|High];[right;lia|].
apply NNPP;intro Bad;apply Clear;exists ws,item,b,len,c,k;auto 8. }
pose proof(Carry _ Away(fun b len P=>proj2(Bounds b len P)))as Kept.
intros(w & q & b & len & c & k & Other & Alloc & Seg & _ & _ & Bad).
destruct(live_cache_unique t ws next w q New Other)as(_ & ->).
exact(Bad(Kept b len c k (Back b len Alloc) Seg)).
Qed.
End Qz2486.

Module Qz2487.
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
Import Qz2486 Qz21ad Qz1f47 Qz1f4f Qzd4 Qz1f4a Qz3d1 Qz8b1 Qz1350 Qz15af Qz1be6.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.

(* Both LOG and SELFDESTRUCT write into the active frame's packet. Only
   heap allocations need a lower bound relative to the root message. *)
Definition receipt_packet_floor {F}(x:state 64 F) ev (msg:word 64):=
forall b len,packet_allocations x ev b len ->w2n msg+176<=w2n b.




Lemma packet_floor_log {F}(x s:state 64 F) ev msg Q:
memory s=memory x ->receipt_packet_floor x ev msg ->owned_merge_log s ev Q ->
forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor (l & data & count & cap & Slot & (Ptr & _ & Size) & _ & _ & _ & _ & Bound & _) l' d S D Low.
rewrite Slot in S;injection S as <-;rewrite Ptr in D;injection D as <-.
apply(Floor data (8*cap));right;exists l,cap.
unfold gas_cell in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End Qz2487.

Module Qz2488.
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

Import Qz1f4f Qz21b4 Qz21b1 Qzd4 Qz3 Qz17c Qz3e4 Qz172e Qz4a Qz2c2 Qzde Qz1376 Qz8b1 Qz23 Qz11ff Qz3de Qz18 Qz1da Qz136c Qz2ac Qz5d5 Qz1980 Qz18bd Qz3dc Qze1 Qz18b3 Qz1870 Qz81 Qz54 Qz55 Qz165f Qz321 Qz18ad Qz5 Qz1e Qz1732 Qz173 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Import Qz2487 Qz3d1 Qz2e5 Qz60b Qz1981 Qz3b9 Qz1377 Qz1f4a Qzd4.

Definition receipt_packet_stack {F}(x:state 64 F) msg:=
forall ev rec tail,current_chain x ev rec tail ->
forall p r,List.In (p,r)((ev,rec)::tail) ->receipt_packet_floor x p msg.

Lemma receipt_packet_start {F}(head:state 64 F) msg:
root_structure(initial_frames head) ->beacon_packet_fields head ->
receipt_packet_stack (initial_frames head) msg.
Proof.
intros(e & top & E & R & Tag) Fields ev rec tail (A & C & Ch) p r I.
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ e top _ Ch _(spill_root(initial_frames head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as <- <-.
destruct(Fields e top E R)as(l & _ & _ & Slot & Scr & _ & Above).
intros b len Hit;change(packet_allocations head e b len)in Hit.
destruct Hit as[D|(v & cap & Name & Data & _ & _ & Low & _)].
- exfalso;exact(scratch_owned_no_relocation head e b len Scr D).
- rewrite Slot in Name;injection Name as <-;pose proof(Above b Data);lia.
Qed.
End Qz2488.

Module Qz2489.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qzf64 Qz1f4b Qz20b3 Qz205d Qz1f4f Qzd4 Qz1893 Qz188f Qz189f Qz1f4a Qz4a Qzde Qz1376 Qz3d1 Qz8b1 Qz1374 Qz2e5 Qz136c Qz1b65 Qze93 Qz54 Qz60b Qz5 Qz3b9 Qz3ca Qz1375.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition ample_log {F}(s:state 64 F) ev:=
forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 16<>panSem.Word(n2w 1).

(* Every packet in the chain can be resumed. Its heap allocations
   follow the still-live allocations of every older frame. *)
Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => ample_log s ev /\packet_order s tail /\
forall b len,packet_allocations s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b
end.

Definition receipt_order {F}(s:state 64 F):=
forall ev rec tail,current_chain s ev rec tail ->packet_order s ((ev,rec)::tail).

Lemma receipt_order_start {F}(head:state 64 F):
root_structure(initial_frames head) ->beacon_packet_fields head ->receipt_order(initial_frames head).
Proof.
intros(e & top & E & R & Tag) Fields ev rec tail (A & C & Ch).
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ e top _ Ch _(spill_root(initial_frames head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l & _ & _ & Slot & _ & Cap & _).
split;[|split;[exact Logic.I|intros b len Item p r []]].
intros q d Name _;change(gas_cell head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as <-.
change(gas_cell head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.

Lemma receipt_order_log {F}(s:state 64 F) ev rec tail l:
receipt_order s ->current_chain s ev rec tail ->xinv ev rec tail l s ->
log_tail_apart s ev tail /\gas_cell s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain (_ & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Data & _) & _) & _) & _) & _ & L).
destruct(Order ev rec tail Chain)as(Big & _ & Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d (8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))
p r I b len (or_introl R)).
- rewrite L in Slot;injection Slot as <-;exact(Big l data L Data).
Qed.

Lemma packet_order_back {F}(s t:state 64 F) frames:
packet_order s frames ->
(forall p r,List.In(p,r)frames ->ample_log s p ->ample_log t p) ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
packet_order t frames.
Proof.
induction frames as[|[e c] tl IH];[intros;exact Logic.I|].
intros(Big & Old & Before) Next Back;split;[exact(Next e c (or_introl eq_refl) Big)|].
split.
- exact(IH Old (fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len (Back e c (or_introl eq_refl)b len A)
p r I a n (Back p r (or_intror I)a n B)).
Qed.

Lemma ample_parked {F}(s t:state 64 F) ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->ample_log s parent ->ample_log t parent.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as <-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.

Lemma receipt_order_advance {F}(s t:state 64 F) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->receipt_order s ->startup_stack t ev rec ->observed_equal s t ev rec ->
(ample_log s ev ->ample_log t ev) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b) ->
receipt_order t.
Proof.
intros Current N Full Old (Et & Ct & _) Obs Big Advance e top rest (E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
destruct(Old ev rec tail Current)as(Ample & Prior & Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(packet_order_back s t tail Prior _ Back).
intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(ample_parked s t ev p r High Fr Above (Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.

Lemma receipt_order_frame {F}(s t:state 64 F):
state_frame t=state_frame s ->receipt_order s ->receipt_order t.
Proof.
intros Eq Old ev rec tail (E & R & Ch).
rewrite(f_equal (@globals 64 _) Eq:globals t=globals s)in E,R.
pose proof(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Eq)) Ch)as Chain.
refine(packet_order_back s t _ (Old ev rec tail (conj E(conj R Chain))) _ _).
- intros p r I Big;change(ample_log(state_frame t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(packet_allocations(state_frame s)p b n);rewrite <-Eq;exact A.
Qed.

Lemma ample_headers {F}(s t:state 64 F) ev rec:
active_child s ev ->active_child t ev ->frame_record ev ->full_packet s ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
ample_log s ev ->ample_log t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,active_child t e ->e=ev)by(intros e E;unfold active_child in B,E;rewrite B in E;now injection E).
refine(capacity_headers s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold active_child in A,E;rewrite A in E;injection E as <-;exact Big.
Qed.
End Qz2489.

Module Qz248a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qz1372 Qz1afc Qz1b08 Qz3c9 Qz1899 Qz189f Qz1a9 Qz4a Qz1376 Qz1ae9 Qz1582 Qz1aff Qz18 Qz1374 Qz2c Qz136c Qz188c Qz15af Qz81 Qz5 Qz1e Qz1895.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem jump_owned {F} conditional(a out:state 64 F) root stack ev rec tail l:
eval a frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->forall x,owned_packet_cell a ev x ->memory out x=memory a x.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w(jump_byte conditional)):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:priced_stack_at a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(priced_dispatch_footprint a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(jump_frame_banks conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
(* every cell below ev or at +88/+136, or at least ev+280, outside the pc and handler fields *)
assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
bank_apart a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]];
[rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(jump_frame_cell conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
intros x A.
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(active_cell_shape a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
Qed.

Theorem calldata_owned input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
forall x,owned_packet_cell a ev x ->memory out x=memory a x.
Proof.
intros D start Site Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct calldata_nullary_route as(R & Fn).
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:priced_stack_at a op)by(left;right;right;right;left;reflexivity).
destruct(priced_dispatch_footprint a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(proj2(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x /\w2n x<w2n ev /\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
bank_apart a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:kept_class ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
Qed.
End Qz248a.

Module Qz248b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qzf64 Qz22c1 Qz1cfd Qz208e Qz205d Qz22c2 Qz22c3 Qz1b10 Qz1b08 Qzd4 Qz1893 Qz188f Qz189e Qz1899 Qz189f Qz1a9 Qz4a Qz1376 Qz3d1 Qz8b1 Qz18 Qz1374 Qz2c Qz136c Qz15af Qz1afd Qze93 Qz2487 Qz2488 Qz1576 Qz1377 Qz5 Qz1fc5 Qz15ac Qz3b9 Qz3ca Qz159 Qz1375 Qz4f.
Import Qz188c Qz1867 Qz136f Qz670 Qz1aff.
Import Qz1f4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

(* Keep the segment property fixed across non-allocating instructions.
   This also transports ownership witnesses indexed by the input state. *)
Definition packet_segments {T}(x:state 64 T)(Q:word 64->N->Prop):=
forall ev rec tail,current_chain x ev rec tail ->
forall p r,List.In (p,r)((ev,rec)::tail) ->
forall b len,packet_allocations x p b len ->Q b len.

Definition above_message (msg b:word 64) (_:N):=w2n msg+176<=w2n b.

Lemma packet_survivor (s t:S) ev rec tail root stack PropertyOfSegment:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->packet_segments s PropertyOfSegment ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->PropertyOfSegment b len) ->packet_segments t PropertyOfSegment.
Proof.
intros Current N Full Old (Et & Ct & _) Obs Advance e top rest (E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
intros p r [Pair|I].
- injection Pair as <- <-;exact Advance.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
intros b len Alloc;exact(Old ev rec tail Current p r (or_intror I) b len
(parked_allocations_high s t ev p r High Fr Above (Full p r I) b len Alloc)).
Qed.

Import Qz2489.
Definition ordered_segments (s:S) Q:=packet_segments s Q /\receipt_order s.

Lemma ordered_steady (s t:S) ev rec tail root stack Q:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->ordered_segments s Q ->startup_stack t ev rec ->observed_equal s t ev rec ->
(ample_log s ev ->ample_log t ev) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
ordered_segments t Q.
Proof.
intros C N Tl (Old & Order) St Obs Cap Back.
split.
- refine(packet_survivor s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec (or_introl eq_refl) b len (Back b len A)).
- exact(receipt_order_advance s t ev rec tail root stack C N Tl Order St Obs Cap
(fun b len A=>or_introl(Back b len A))).
Qed.

Lemma packet_bank_dispatch (s t:S)ev rec tail root stack l (op:word 8) hp PropertyOfSegment:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
extended_bank_byte(w2n op)=true ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(frame_dispatch_call,s)=(None,t) ->current_chain s ev rec tail ->
ordered_segments s PropertyOfSegment ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(relocated_segment s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(Xt & Del).
destruct(extended_bank_byte_frame s t ev rec hp (w2n op) Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
split;[exact Xt|split;[exact Obs|]].
refine(ordered_steady s t ev rec tail root stack PropertyOfSegment Chain N (proj1(proj2(proj1(proj2 X)))) Old (proj1 End) Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A & B & K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma packet_short_dispatch (en out:S)root stack ev rec tail l (op:word 8) hp PropertyOfSegment:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
(early_dispatch_exit en op \/short_stack_at en op) ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(frame_dispatch_call,en)=(None,out) ->current_chain en ev rec tail ->
ordered_segments en PropertyOfSegment ->xinv ev rec tail l out /\observed_equal en out ev rec /\ordered_segments out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(executing_stack_floor en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(short_keeps_headers en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J & Cells).
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(early_exit_frame_catalog en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(short_stack_frame_catalog en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys & W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->gas_cell out ev i=gas_cell en ev i).
{ intros i I;destruct(operand_header ev rec i Fe Gap I);now apply Cells. }
assert(Bank:bank_words en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
assert(Own:forall a,owned_packet_cell en ev a ->memory out a=memory en a).
{ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(anc_active_cell ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite frame_slot_offset in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite <- (Fields 8) by auto;exact B|rewrite <- (Fields 232) by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(packet_state_precise en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite frame_slot_offset in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(reserved_allocated en p r b len x (full_pair en p r(Tl p r I)) Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;apply W;lia. }
split;[exact Obs|].
exact(ordered_steady en out ev rec tail root stack PropertyOfSegment Chain N Tl Old (proj1 Wo) Obs
(ample_headers en out ev rec Ev (proj1(proj1 Wo)) Fe Act (fun a A _=>Own a A))
(active_packet_back en out ev rec Act Own)).
Qed.

Import Qz1afc Qz248a Qz1ae9 Qz1582 Qz81 Qz1e Qze6a Qze6b.
Local Opaque opcode_effect_check stack_effect.

Lemma packet_unchanged (s t:S) ev rec tail root stack l PropertyOfSegment:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_segments s PropertyOfSegment ->bank_words s t ev rec ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
ordered_segments t PropertyOfSegment.
Proof.
intros C N (_ & (Act & Tl & _) & _) Old (Exec & Obs) Keep.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
exact(ordered_steady s t ev rec tail root stack PropertyOfSegment C N Tl Old (proj1 Exec) Obs
(ample_headers s t ev rec (proj1 C) (proj1(proj1 Exec)) Fr Act (fun a A _=>Keep a A))
(active_packet_back s t ev rec Act Keep)).
Qed.

Theorem packet_priced input ctxt s0 k (s t:S) root stack ev rec tail (op:word 8) hp l PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
priced_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->current_chain s ev rec tail ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_segments s PropertyOfSegment ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(B:extended_bank_byte(w2n op)=true ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment)
by(intro Test;exact(packet_bank_dispatch s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(calldata_xinv input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call))|].
exact(packet_unchanged s t ev rec tail root stack l PropertyOfSegment C N X Old
(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call)
(calldata_owned input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(jump_xinv cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(jump_frame_banks cond s t ev rec Fetch M Fr Gap (proj1 X) Call))|].
exact(packet_unchanged s t ev rec tail root stack l PropertyOfSegment C N X Old
(jump_frame_banks cond s t ev rec Fetch M Fr Gap (proj1 X) Call)
(jump_owned cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(packet_short_dispatch s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End Qz248b.

Module Qz248c.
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
Import Qz21bc Qz1f47 Qz1f4f Qz1f4a Qz3d1 Qz2e5 Qz1b67 Qz248b Qz2488 Qz1be6 Qz1981 Qz60b Qzf0d.
Open Scope N_scope.
Import ListNotations.

(* One runtime witness covers every packet, including suspended frames. *)
Definition packet_owner {F}(x:state 64 F)bs tx msg fence first:=
exists owns,runtime_tables_owning x bs tx msg fence first owns /\
packet_segments x owns.

Lemma packet_owner_start {F}(head:state 64 F)bs tx msg fence first owns:
root_structure(initial_frames head) ->beacon_packet_fields head ->
runtime_tables_owning (initial_frames head) bs tx msg fence first owns ->
packet_owner (initial_frames head) bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
(* The initial bound holds for every base, including b itself. *)
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.

Lemma packet_owner_move {F}(x y:state 64 F)bs tx msg fence first:
packet_owner x bs tx msg fence first ->
preserves_regions x y bs tx msg fence first ->
(forall Q:word 64->N->Prop,packet_segments x Q ->packet_segments y Q) ->
packet_owner y bs tx msg fence first.
Proof.
intros(owns & Rt & Old) Move Keep.
destruct(Move owns Rt)as(more & R & Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len (Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.

Theorem packet_owner_reserved {F}(start x:state 64 F)bs tx msg fence first:
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->
reserved_full_head start x bs tx msg fence first /\
forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p.
Proof.
intros Full Floor (owns & R & All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len (or_introl D))
(Floor ev rec tail C p r I b len (or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:packet_allocations x p data (8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End Qz248c.

Module Qz248d.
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
Import Qzd65 Qz1833 Qz2011 Qz8b7 Qz1e6f Qz167d Qz1729 Qzd52 Qz1ba Qz18 Qzed2 Qz11fb Qzf0d Qz5 Qz6a5 Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma group_separated {F}(x:state 64 F)tx log b len:
journal_group x log b len ->journal_separated x tx log b len.
Proof.
intros(h & items & count & _ & _ & _ & N & Gr & _ & Cover & _) cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as <-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q & A & I).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(q=r)by(exact(reusable_address_unique x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k (or_introl(conj eq_refl eq_refl)) S).
Qed.

Lemma replay_live_end {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
rollback_live last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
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
pose proof(restore_head_live_p en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv W)as(cnt & items & Next).
exists cnt,prior,items;exact Next.
Qed.

Lemma replay_separation_end {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
runtime_tables_owning x bs tx msg fence first owns ->owns b len ->
journal_separated x tx log b len ->group_pass x y log ->journal_separated y tx log b len.
Proof.
intros(rn & prior & items & Live) Rt O Sep Group.
pose proof(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn (ex_intro _ items Live)) Rt O Sep
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Low & Size & End).
apply group_separated;refine(proj1(Group b len (fun _=>False) Low Size _ G)).
intros hp H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.
End Qz248d.

Module Qz248e.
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
Import Qz22e9 Qz1833 Qz2011 Qz184b Qz8b7 Qz46d Qz1e6f Qz167f Qz167d Qz4a Qzde Qz1376 Qz3d1 Qz1ba Qz18 Qz54 Qz2485 Qz248c Qz248d Qz1981 Qz1377 Qz11fb Qz5 Qz159 Qz22e7 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition parked_journal {F}(x:state 64 F) (frames:list(word 64*word 64)) bs pl rows n bo arr tx log buf msg fence first:Prop:=
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment x p b len ->journal_separated x tx log b len).

Lemma parked_journal_end {F}(x mid ep en:state 64 F) child rec frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->current_chain x child rec frames ->packet_owner x bs tx msg fence first ->
(forall p q,List.In(p,q)frames ->frame_record p) ->tail_full x frames ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame mid=state_frame x ->
evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
parked_journal x frames bs pl rows n bo arr tx log buf msg fence first ->
parked_journal en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C (owns & Rt & Seg) Frames Pack Links Bounds Mid Call End ((address & Live) & Sep).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
assert(Path:exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame en=state_frame last).
{ destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exists mid,mid;exact(conj Mid(conj (wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(caller_table_links_frame x e Xe Links)as Le.
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)
as(_ & _ & H & _ & Groups).
split.
- exists address;exact(rollback_live_frame last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye
(replay_live_end e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(epilogue_trans x e en(epilogue_frame x e Xe)(epilogue_trans e last en H(epilogue_frame last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P & Roof & _).
destruct(Pack p q I)as(tab & k & nodes & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof;change(w2n heap_limit)with scratchStart in High.
assert(Back:relocated_segment x p b len).
{ refine(relocated_back_five x en p tab b len Pub _ _ L).
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i [<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
refine(replay_separation_end x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt
(Seg child rec _ C p q (or_intror I) b len (or_introl Back)) (Sep p q I b len Back) _).
apply(pass_end x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,heap_ptr_at e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold heap_ptr_at in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound (Qz1833.group_frame x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
Qed.
End Qz248e.

Module Qz248f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd65 Qzd4 Qz127e Qz12fe Qzd5d Qz129a Qz6f5 Qze97 Qz5 Qz8f2 Qz6a5 Qzd60.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

(* The block's protected prefix rules out an earlier warm-table header. *)
Lemma runtime_handle_order {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall spec,List.In spec message_access_rows ->
w2n bs<=w2n(load_table(memory s)msg(record_offset spec)).
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) spec In.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(row_binding_member s msg message_access_rows warm spec Warm In)as(pr & actual & po & Eq & Slot & _).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
destruct Slot as(_ & Cell);unfold gas_cell in Cell;unfold load_table;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];
change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.

Definition live_lookup_core {F}(s:state 64 F):=
exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
linked_code_cache s tx (block_key_address bs) /\read_indexes s bs tx.

Lemma handles_from_core {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
live_lookup_core s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R (bs' & tx' & B & T & Rest).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
split;[exact(conj R Rest)|split].
- exact(runtime_handle_order s bs pl rows n bo arr tx log builder msg fence first R (Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(runtime_handle_order s bs pl rows n bo arr tx log builder msg fence first R (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qz248f.

Module Qz2490.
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
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Import Qz1557 Qz10bf.
Theorem account_mark_framed_word {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot s (if block then bs else tx)(if block then 72 else 8)(table_address target) ->
reusable_instance_ready s hp target ->apart_from(fun c k=>c=b /\k=len)target ->
mapped s ->has_word s(strlit "addr")addr ->evaluate(catalog_read_mark block,s)=(None,t) ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->contained_word b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address target))).
{ destruct block;[exact(withdrawal_field_value s "bs" bs 72 _ Bs Slot)|exact(withdrawal_field_value s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Entry:state_frame en=state_frame s)by reflexivity.
assert(Tab:has_word en(strlit "t")(table_address target))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:reusable_instance_ready en hp target).
{ destruct Ready as(L & W & Wide & Rep);refine(conj L(conj W(conj Wide _))).
apply(reusable_contents_frame s en hp hp _ _ _ (table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(separated_row_set_word en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj (proj1(apart_as_segments _ _)Sep b len(conj eq_refl eq_refl)) Cell)))).
Qed.
End Qz2490.

Module Qz2491.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2490 Qzd65 Qz1f0d Qz1c13 Qz1f32 Qz1f38 Qz20f7 Qz6aa Qzc3f Qz3 Qz1 Qz1531 Qz18 Qzc3d Qz54 Qze97 Qz5 Qz670 Qzd60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Lemma original_mark_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) Addr Run a Low High.
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & Slot & _ & Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready & Clear).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A & B & C).
cbn[function_body guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(ret_const _ _ _ _ End)).
refine(account_mark_framed_word s mid true bs tx hp q addr (n2w 88)(w2n bs+80-88) a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size (-> & ->) Seg;exact(Clear _ _ _ _ Own Seg).
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem original_mark_forest {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->mapped mark ->state_frame mark=state_frame s ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->
state_frame before=state_frame marked ->
cache_prefix before ws item kb bs pl rows n bo arr tx log builder msg fence first ->
exists lo hi,88<=lo /\hi<=w2n ws /\published_witness_forest before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)
as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_ & _ & _ & _ & Base & _);unfold sourceBase in Base.
assert(P:cache_placed before ws bs).
{ apply(cache_placed_slab s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory s). }
destruct P as(lo & hi & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
destruct Cb as((top & _ & _ & _ & _ & Ready) & _ & _ & hp & o & f & w & (H & _ & Limit & BT & TF & FM & MF & FH & Bs & _) & _).
assert(Block:block_witness_forest before ws bs lo hi).
{ refine(forest_graph_frame before before ws bs lo hi bound kinds live child Graph Bs _ (proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(block_witness_forest_at_state before ws bs lo hi Block))).
Qed.
End Qz2491.

Module Qz2492.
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
Import Qz20f5 Qz20ef Qzfda Qz1c3 Qz1eed Qz450 Qz1a9 Qz32a Qz23 Qz152b Qz876 Qz18 Qz18e0 Qz20f3 Qz5d5 Qz5f7 Qzc3d Qz1067 Qz81 Qz11c8 Qze3 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition before_output_dispatch:=outside_names(map strlit ["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).

Example dispatch_after_output_checked:
forallb(cut_entry alloc_output_mark invokes_dispatch before_output_dispatch)(functions guestAst)=true /\
before_cut alloc_output_mark invokes_dispatch before_output_dispatch Qz1e.entry_call=true /\
before_cut alloc_output_mark invokes_dispatch before_output_dispatch frame_dispatch_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem dispatch_reader_ready input ctxt s0 k sys s lower ws lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->lower<=clock s ->
88<=lo ->hi<=w2n ws ->published_witness_forest s ws lo hi ->reader_ready s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Sys)as(q & out & Mark & Init & Before).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Init Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(paired_source_arena storage_read_mark start s after_storage_mark lower (proj1 ProofBatch0092.Qz20f5.read_excluded)(proj2 ProofBatch0092.Qz20f5.read_excluded)
eq_refl eq_refl _ _ _ M Base U P _ (reached_trans _ _ _ _ _ _ Sys At) Time).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
+ vm_compute;reflexivity.
- split;[exact(output_descendant_sponge start out s output_init after_storage_mark M Base eq_refl Init Path)|].
destruct(output_descendant_root_constants start out output_init after_storage_mark s M Base eq_refl Init Path)
as(root & hash & nib & T & H & K & Low & End).
destruct Work as(_ & _ & _ & n & Kn & Fit).
pose proof(eq_trans(eq_sym K)(eq_trans (dispatch_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At) Kn))as E;injection E as <-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
Qed.
End Qz2492.

Module Qz2493.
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
Import Qz8c3 Qzd65 Qzdef Qz1574 Qz1575 Qz182c Qz182d Qz182f Qz184b Qz1861 Qz1860 Qz8b7 Qzd4 Qz3 Qz1 Qz8d5 Qz184e Qzd52 Qz18 Qzdf7 Qz185f Qz54 Qz1659 Qz5 Qzc08 Qz8f2 Qz16da Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_block_reservations {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->account_block_key s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (linked_mark_support en O tab key TargetE) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
exact Own.
Qed.

Theorem storage_mark_reservations {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G R M After Order Before Rows K Run X Rx.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:supported_mark en O tab key).
{ exact(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE (or_introl(or_introl Reg)) Order). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark Q T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
exact Own.
Qed.
End Qz2493.

Module Qz2494.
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
Import Qzd65 Qz1d09 Qz1f1a Qz1f0d Qz1c13 Qz1f12 Qz184c Qz1574 Qz185b Qz1f11 Qz182c Qz184f Qz182d Qz22ec Qz182f Qz184b Qz1f21 Qz1c32 Qz1f1f Qz1f20 Qz1c46 Qz1c10 Qz1861 Qz2493 Qz1c11 Qz1c0f Qz1860 Qz8b7 Qzd4 Qz3 Qz1385 Qz1 Qz150 Qz8d5 Qz16a Qz1388 Qz1569 Qz1386 Qz1531 Qz44f Qz184e Qzde Qz11ff Qzd52 Qz1f22 Qz18 Qzdf7 Qz2ac Qzd5d Qze93 Qz81 Qz54 Qz1659 Qz1829 Qz5 Qz670 Qzc08 Qz1010 Qz8f2 Qz6ac Qz1530 Qz16da Qz134c Qz159 Qzebc Qz8f Qz14fd Qz4f.
Import Qzf0d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem readable_beacon_block_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->readable_block s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(readable_block_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bs Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_introl SlotE) TargetE T Key V Body).
Qed.

Lemma readable_storage_mark_owned {F}(s t:state 64 F)bs tx msg fence first key result (O:word 64->N->Prop):
mapped s ->readable_block s bs key ->
has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
runtime_tables_owning s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
runtime_tables_owning t bs tx msg fence first O /\
forall b len a,O b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Ready K Run Tables BsR TxR MsgR.
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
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
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (linked_mark_support en O tab key TargetE) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
exact(conj Own Keep).
Qed.

Theorem readable_storage_block_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L key result:
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs key ->
R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\R t.
Proof.
intros R M After Ready Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _).
destruct(readable_storage_mark_owned s t bs tx msg fence first key result O M Ready K Run Tables BsR TxR MsgR)as(Own & Keep).
split.
{ intros ptr Lp Up;apply(Keep (n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold withdrawal_block_regions;do 5 right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(checked_success_heap_growth (function_body guestFn_record_pre_state_read) s t hp (Some(panSem.Return result)) ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(block_mark_mutable s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_block_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.

Theorem readable_storage_block_preserves {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t /\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
destruct(readable_storage_block_rows s t bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L key result M After Ready Rows K Run)
as(Slab & Post).
exact(conj Slab(conj(readable_beacon_block_mark head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready K Run) Post)).
Qed.

Theorem readable_storage_block_reservations {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


exact(proj1(readable_storage_mark_owned s t bs tx msg fence first key result O M Ready K Run Tables BsR TxR MsgR)).
Qed.

Theorem readable_storage_prefix_reservations {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n sponge_frontier<=w2n pl ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
preserves_reservations c mid bs tx msg fence first /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:preserves_reservations c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
refine(buffer_reservations c x1 (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rc0
(N.le_refl 88) _ Order G1 D1 B1 (fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
apply(preserve_reservations_trans c x1 mid bs tx msg fence first Pre).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
refine(storage_mark_reservations head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).

- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(readable_block_frame z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.

Theorem readable_storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
(forall ev rec,frame_record ev ->startup_stack c ev rec ->startup_stack mid ev rec) /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(block_key_address bs)+52<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Site))as Mx.
destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:Qz81.entry_call x1(strlit "htab_set")xs b2 ls2 rt2) end.
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Mark))). }
pose proof(get_storage_rows c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order (N.le_refl _) (N.le_refl _) Site (conj eq_refl eq_refl)(or_introl eq_refl) Enter)as Ready.
refine(startup_stack_above c (set_locals (locals x1) y) ev rec scratchStart Fr (proj1 Fr) _ _ Stack).
+ intros key I.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Qz1531.hset_lookup)as ->.
exact(eq_trans(htab_set_frame_keys (set_locals ls2(dec_clock x1)) y _ (proj1 Mx) E key I)
(f_equal (fun gs=>FLOOKUP gs key) G1)).
+ intros a High;exact(eq_trans(selected_mark_high x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(readable_block_frame z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qz2494.

Module Qz2495.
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
Import Qzd65 Qz1c09 Qz1c13 Qz22ec Qz2494 Qz182f Qz3 Qz1 Qz1c08 Qz18 Qz54 Qz55 Qzed2 Qz2336 Qz2302 Qz1659 Qze96 Qzf0d Qzc08 Qz159.
Open Scope N_scope.

Lemma cache_word_frame {F}(s t:state 64 F) msg:
state_frame t=state_frame s ->forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros E watch (bs & tx & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(preserve_reservations_frame s t bs tx msg f i E X Rt)
(conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item (eq_sym(f_equal (@memory_globals _) E))
(eq_sym(f_equal (@memaddrs 64 _) E))(eq_sym(f_equal (@be 64 _) E))W).
Qed.

(* An arbitrary reservation may come from a different choice of fence
   and first. The global handles still identify the same bs and tx. *)
Lemma cache_word_move {F}(s t:state 64 F)bs tx msg fence first ws item next:
(exists Y,runtime_tables_owning s bs tx msg fence first Y) ->
live_cache s ws item ->live_cache t ws next ->
preserves_reservations s t bs tx msg fence first ->
(forall hp,heap_ptr_at s hp ->forall b len,
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
apart_from(watched_region b len)item ->apart_from(watched_region b len)next) ->
forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros (Y & hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & B & T & _)
(old & Ptr & _ & _ & _ & C) (top & _ & _ & _ & _ & K & (_ & Sl) & _ & _ & V & Size & Str & Ready)
Move Next watch (bs0 & tx0 & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
destruct Rt as(h & os & fs & ws0 & P & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Rest).
rewrite B in Bs;injection Bs as <-;rewrite T in Ts;injection Ts as <-.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(R:runtime_tables_owning s bs tx msg fence first X).
{ exists hp,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists bs,tx,fence,first,X,b,n;refine(conj Low(conj(Move X R)(conj O(conj High(conj Cell _))))).
intros stop w q (K' & (_ & Sl') & _ & _ & V' & Size' & Str' & Ready').
rewrite K in K';injection K' as <-.
assert(E:q=next).
{ refine(reusable_address_unique t stop top q next
(conj V'(conj Size'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ Ready'))))
(conj V(conj Size(conj Str(fresh_contents_reusable _ _ _ _ _ _ Ready)))) _).
congruence. }
subst q.
destruct Rest as(_ & _ & _ & _ & _ & Fit).
destruct(Fit b n O)as(L & Len & End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.

Lemma cache_word_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:
mapped s ->readable_block s bs addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros M Ready K Run (Live & _ & _ & h & o & f & w & Lay & _) Post.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(RM:runtime_tables_owning s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(cache_word_move s t bs tx msg fence first ws item item (ex_intro _ base RM) Live
(proj1 Post) _ (fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(readable_storage_mark_owned s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End Qz2495.

Module Qz2496.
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
Import Qzc09 Qz1eea Qz20eb Qz20ef Qz20da Qz20ee Qz20ea Qz20ed Qz17c Qz1eed Qz450 Qz44f Qz1a9 Qz23 Qz41a Qz18 Qz2ac Qz5d5 Qz5f7 Qzc3d Qz1067 Qz81 Qz11c8 Qz54 Qz150f Qzc54 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz1073 Qz11d0 Qz1d13 Qz159 Qz63 Qz4f Qzc0d.
Import Qz2301.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The caller may be an ordinary transaction. Recover the workspace from the
   dispatch prefix and reuse the checked suffix footprint and trie export. *)
Theorem dispatch_trie_tail input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1e.entry_call start main sys ->reached main sys trie_suffix s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->witness_storage_cache s hp ws item ->
evaluate(trie_suffix,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists h,heap_ptr_at t h /\witness_storage_cache t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(returning_marked_heap_floor trie_suffix s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[exact Ptr|].
refine(witness_cache_segment_frame s t hp top ws item C Grow Dom Byte
(run_keeps_key _ _ (proj1 ProofBatch0092.Qz20ee.ws_frame)(trie_suffix,s)Code(proj2 ProofBatch0092.Qz20ee.ws_frame)_ _ Run) _).
intros b n a Region Cell.
destruct Work as(Floor & _ & _ & nib & K & Low).
pose proof(dispatch_nibble_origin input ctxt s0 k sys trie_suffix s D Sys At)as Eq.
destruct C as(_ & _ & _ & End & Ready).
assert(Range:w2n ws<=w2n a /\w2n a+8<=w2n hp).
{ unfold contained_word in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia.
- destruct(instance_span s hp item b n Ready Seg);lia. }
exact(trie_older_word start s t ret nib hp a lower M (declaration_base _ _ _ D) Root U P H Limit
(eq_trans Eq K) ltac:(lia) ltac:(lia) (proj2 Range) Run Time).
Qed.

Theorem dispatch_trie_reader input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1e.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(dispatch_root_cache input ctxt s0 k sys x z lower hp hp ws item v D Sys
(reached_trans _ _ _ _ _ _ At Read) U P H (conj(N.le_refl _)(proj1(proj2 O))) Work (witness_cache_frame_eq s x hp ws item Frame WC) Get
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(heap_ptr_at(state_frame t)h);rewrite Done;exact Hz|exact(conj(witness_cache_frame_eq z t h ws item Done Cz)Sep)].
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
destruct(published_trie_export s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest (proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae (ex_intro _ h(conj He(conj(proj1 Bz)(witness_cache_frame_eq z e h ws item Entry Cz))))
Sep Bounds Call)as(top & next & Hy & Grow & Cy & Away & _).
assert(Hu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Next;exact Hy).
destruct(dispatch_trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|exact(conj(witness_cache_frame_eq last t fin ws next Exit Cf)Away)].
Qed.

Theorem dispatch_after_mark_cache input ctxt s0 k sys s t lower hp ws item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next /\
(forall base len a,owns base len ->contained_word base len a ->
w2n sponge_frontier<=w2n a ->
(forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->
memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Sep Bounds Run Time.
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
destruct(dispatch_trie_reader input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|split;[exact(witness_cache_frame_eq z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal (@memory 64 _) Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(after_storage_mark,s))))by(rewrite Run;exact Time).
refine(dispatch_storage_word input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H
(proj1(proj2 O)) (eq_trans Eq K) Floor (Low nib (eq_trans Eq K)) _
(dispatch_cache_owned input ctxt s0 k sys s hp ws item lower owns D Sys At U P H (proj1(proj2 O)) Work WC Sep End)
Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End Qz2496.

Module Qz2497.
Import Qz2495 Qz2336 Qz2302 Qz182f Qzd65.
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
Import Qz1c12 Qz1c09 Qz1f31 Qz1ef7 Qz1ef5 Qz20ef Qz2f2 Qz17c Qz1eed Qz450 Qz1850 Qz1a9 Qz23 Qz455 Qz1321 Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qz11c8 Qz2334 Qz2496 Qzc54 Qze3 Qze99 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159.
Import Qz22f1 Qz1c13 Qz20d6 Qz1f38 Qzc09 Qzd4 Qz1390 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition read_segments bs tx msg (tables:list table_instance) (b:word 64)(len:N):=
(b=bs /\len=80) \/ (b=tx /\len=72) \/ (b=msg /\len=176) \/
exists r,List.In r tables /\instance_segments r b len.

Definition resume_segments bs tx msg kb tables b len:=
read_segments bs tx msg tables b len \/ (b=block_key_address bs /\len=64) \/ (b=kb /\len=32).

Theorem dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=resume_segments bs tx msg kb tables in
reached Qz1e.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->storage_key_order bs tx ->
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->apart_from(cache_regions ws item)r) ->
reader_ready s ws ->cache_record_gaps bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch) /\
exists next,cache_record_gaps bs tx msg next /\
(cache_placed s ws bs ->cache_placed t ws bs) /\
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order (h & Ptr & _ & _ & Min & WC) Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Group & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->
w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]];try solve[lia].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Order;intros b len [I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:apart_from X item).
{ intros b len c k [I|[(-> & ->)|(-> & ->)]] Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & In & Part)]]].
+ destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
+ exact(proj1(proj2(Loc c k Seg))).
+ exact(proj2(proj2(Loc c k Seg))).
+ destruct(Sep r In c k b len (or_intror Seg) Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_ & (_ & Slot) & _ & Span0 & Ready0).
pose proof(proj2(instance_span s hp item (table_address item)88 Ready0 (or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws /\len=w2n(table_address item)-w2n ws) \/
(b=bs /\len=w2n(block_key_address bs)+64-w2n bs)).
assert(Hold:apart_from hold item).
{ intros b len c width [Own|[(-> & ->)|(-> & ->)]] Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(instance_segment_after_header s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold segment_apart;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\apart_from(watched_region b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L & W & E);refine(conj L(conj W(conj E _))).
intros u m c k (-> & ->) Seg;exact(Hold b len c k I Seg). }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader
(fun b len c k I=>proj2(proj2(proj2 I)) b len c k (conj eq_refl eq_refl))
(fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I))))) Run Time)
as(stop & next & Top & Ready & AllSep & AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:apart_from X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0088.Qz1ef7.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names (strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(LayoutKeep:forall a,lookup_layout_cell bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a [C|[C|[C|(r & b & len & I & Sg & C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(cache_word_move s t bs tx msg fence first ws item next _
(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC)))))
(ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready)))))
(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte LayoutKeep) _).
- exists (message_table_regions bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size (-> & ->) Seg.
unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-.
exact(AllSep b len d size (conj L(conj Width(conj End Disj))) Seg). }
exists next;split.
- intros c k Sg;split.
+ pose proof(Protected bs (w2n(block_key_address bs)+64-w2n bs)c k (or_intror(or_intror(conj eq_refl eq_refl))) Sg)as Zone.
unfold segment_apart in Zone;destruct Order;lia.
+ split.
* apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
* apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo & hi & Minimum & Placed).
exists lo,hi;split;[exact Minimum|].
apply(cache_bounded_frame s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws (w2n(table_address item)-w2n ws) a (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _).
- unfold contained_word;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+ intros b len [Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) Sg);[right|left];assumption.
+ split.
* intros b len [Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) Sg);[right|left];assumption.
* exists stop,old,fresh,warm;split.
-- apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len [Ws|Sg] Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.

Theorem dispatch_resume_layout input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=resume_segments bs tx msg kb tables in
reached Qz1e.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->storage_key_order bs tx ->
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->apart_from(cache_regions ws item)r) ->
reader_ready s ws ->cache_record_gaps bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
store_read_layout start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_ & next & Gaps & _ & Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _ (conj Cache Order)))).
intros b len c k (-> & ->) Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End Qz2497.

Module Qz2498.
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
Import Qz1f0d Qz1c13 Qz227b Qz20d7 Qz2287 Qz212d Qz2134 Qz1f20 Qz105f Qzd4 Qz3 Qz1 Qz1a9 Qzde Qz1bef Qzf21 Qz18 Qzdf7 Qz1765 Qz185f Qz1c4f Qz2ac Qz1067 Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2333 Qz2334 Qz2302 Qz5 Qzc08 Qz1010 Qz8f2 Qz6ac Qz129f Qz4f.
Import Qz2491 Qz22ef Qz1f38 Qz20f7 Qze3 Qz670 Qz1f31 Qzc3d Qz2492 Qz2497 Qz8b8 Qz23 Qz5d5 Qz1e.
Import Qz22ec Qz2304.
Import Qz22f1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem store_original_layout {F}(h x:state 64 F) bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt:
mapped h ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed h ws bs ->w2n kb+128<=w2n ws ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz81.entry_call x(strlit "get_storage_original")args p ls rt ->
p=function_body guestFn_get_storage_original /\
let c:=set_locals ls(dec_clock x)in
cache_placed c ws bs /\cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
readable_block c bs target /\has_word c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)
as(Slab & Cx & Keys & Shape & _).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
split;[reflexivity|].
split.
{ refine(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia) H). }
split;[exact(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(readable_block_frame x c bs target eq_refl (Keys target Key)) Addr).
Qed.

Definition store_read_seed {F}(start h:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,
w2n ws<=w2n bs /\witness_cache_after_workspaces start ws /\
cache_record_gaps bs tx msg cache /\
cache_placed h ws bs /\w2n kb+128<=w2n ws /\
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b /\
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\frame_record ev /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb /\
storage_key_order bs tx /\
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) /\
target_slot_safe ev cm kb /\
gas_cell h ev 112=Word cm /\gas_cell h cm 32=Word target /\readable_block h bs target /\
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first.

Lemma current_layout_frame {F}(start s t:state 64 F)msg:
state_frame t=state_frame s ->store_read_layout start s msg false ->store_read_layout start t msg false.
Proof.
intros E (ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & W & L & A & C & O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(cache_frame_eq s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C) O)))).
Qed.

Theorem store_read_sites input ctxt s0 k lower sys h msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
mapped h ->store_read_seed start h msg ->
forall site x args p ls rt f,lreach(function_body guestFn_op_sstore)h site x ->
calls_here site f args ->Qz81.entry_call x f args p ls rt ->
(f=strlit "get_storage_original" ->store_read_layout start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->store_read_layout start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ev & kb & a & b & ws & cache & cm & target &
WS & Work & Loc & Placed & PW & Links & Ev & Fr & Kb & K88 & Order & All & Safe & Ptr & Cell & Key & Cache)
site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:apart_from(recipient_region msg)cache).
{ intros c len d size (-> & ->) Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,
lreach(function_body guestFn_op_sstore)h site0 u ->calls_here site0(strlit "get_storage_original")args0 ->
Qz81.entry_call u(strlit "get_storage_original")args0 body ol ort ->
body=function_body guestFn_get_storage_original /\
let c:=set_locals ol(dec_clock u)in
cache_placed c ws bs /\cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
readable_block c bs target /\has_word c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia) Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_ & _ & C & K & Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & z & Visit & Called & Enter & Read & E).
refine(current_layout_frame start z (set_locals ls(dec_clock x)) msg ltac:(rewrite E;reflexivity) _).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> & Pc & C & K & Addr).
set(c:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Hit.
destruct(original_read_split _ h c z target value Hit (path_code _ _ (proj1 M) _ _ Hit) Addr Read)
as[Frame|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & B & AtWitness & Run & Exit)].
+ exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(cache_frame_eq c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C) Order)))).
+ refine(current_layout_frame start done_ z msg Exit _).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C)
(readable_block_frame c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark) A Write)as Ck.
destruct(cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as(Live & Gap & KB & hp & o & f & w & Lay & Apart).
pose proof(reached_trans _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(reached_return_time _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(original_mark_forest c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val
C Pc (path_mapped _ _ _ _ M AtMark) Entry A Write Next
(cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))
as(lo & hi & Minimum & Bound & Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ (N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(dispatch_reader_ready input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(dispatch_resume_layout input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first
hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88
ltac:(lia) Run (N.le_trans _ _ _ Cut Time)).
Qed.

Definition store_handler_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec msg:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
store_read_seed start h msg /\
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz81.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_layout(set_locals ls(dec_clock x))msg.

Theorem handler_table_duties input ctxt s0 k lower s ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
mapped s ->store_handler_duties start lower s ev rec msg ->store_table_duties start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed & Write).
destruct(store_read_sites input ctxt s0 k lower s h msg D Sys At U P Cut (path_mapped _ _ _ _ M At) Seed site x args body ls rt f Lex Here En)
as(Old & Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End Qz2498.

Module Qz2499.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qz10d5 Qzd54 Qz17c Qz450 Qz1a9 Qz32a Qz23 Qz3ac Qz333 Qz152b Qzd52 Qzcca Qz876 Qz1aab Qz1ef3 Qz18 Qz8eb Qze1 Qz81 Qze97 Qz5 Qz1e Qz8f2 Qz6ac Qz1aaa Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Theorem dispatch_journal_bounds input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n heap_limit ->
exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
w2n(block_key_address bs)+64<=w2n log /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st).
{ exists stop;split;[exact Pt|unfold above_floor;lia]. }
destruct(tx_floor_in_attempt st _ Cs Floor (initialized_attempt_tx_zero input ctxt s0 k st D Visit) _ _ From)as(w & W & Bound).
rewrite Ts in W;injection W as <-.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(block_key_above_record _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.

Definition transient_table (s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).

Theorem transient_table_bounds input ctxt s0 k s ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
transient_table s ev rec ->transient_journal s ev rec.
Proof.
intros D start Site (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & J).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))
as(l & H & Cap & _ & Before & After).
rewrite J in H;injection H as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End Qz2499.

Module Qz249a.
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
Import Qz215f Qz212c Qz2144 Qz212f Qz2130 Qz3e4 Qzde Qz1b3d Qz18 Qz247b Qz5 Qz6ac Qz54 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition tracked_setter {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin :=
guarded_input x bs pl rows n bo arr tx log builder msg fence first kb (snd origin) /\
setter_mode x bs tx msg fence first origin.

Theorem setter_prefix {F}(h t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first kb origin lower
r site0 x0 args0:
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(sstore_write_flow h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E ((Ix & prior & address & lo & items & OK & Rows) & Q).
split.
+ split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(destruct Order;lia) After E Rows).
+ exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q).
- intros x y _ (G & D & B & W) (Rows & Q).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin x y
Low Fit Order Gap After G D B (or_introl W) Rows Q).
- intros site f args x body ls rt v z [Prefix|Other] Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active Lex))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)
Lex Call Prefix En Body Ex (All site x Lex))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin x z
Low Fit Order Gap After Gl D B _ (proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);lia.
Qed.
End Qz249a.

Module Qz249b.
Import Qz247b Qz184e Qz1c32.
Import Qz182f.
Import Qz1bef Qz2333 Qz22fd.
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
Import Qz133c Qz1f0d Qz1c13 Qz1f38 Qz20f7 Qz22ec Qz22eb Qz1f31 Qzd4 Qz3 Qz1d10 Qz1eef Qz1a9 Qz8b1 Qz1aad Qz12bc Qz1bef Qzf26 Qz1765 Qz248f Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2498 Qz2333 Qze3 Qz5 Qz1010 Qz1e Qz129f.
Import Qz22f1 Qz2479 Qz229a Qz227b Qz44f Qzd52 Qz18 Qzde Qz4f Qz2ac.
Import Qz1ebf Qz5d5 Qz247a Qz228a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition store_cache_head {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first.

Theorem dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
reached frame_dispatch_call s (function_body guestFn_op_sstore) h ->state_frame h=state_frame s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
store_cache_head s bs pl rows n bo arr tx log builder msg fence first ->
store_read_seed start h msg /\
exists kb cm target,frame_record ev /\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart /\
target_slot_safe ev cm kb /\gas_cell h ev 112=Word cm /\gas_cell h cm 32=Word target /\
readable_key bs tx msg fence first h target.
Proof.
intros D start Site At E Ev (child & rec & a & b & Fr & Lo & Gap & Stack & L)
(bs0 & tx0 & B & T & Code & Reads) Target Head.
pose proof(proj1 Stack)as Ch;unfold active_child in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:lookup_indexes s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & _ & BL & Kb & Fit).
rewrite Bs in BL;injection BL as <-.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & target & Ptr & Cell & Safe & Key).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Mem:memory h=memory s)by exact(f_equal (@memory _ _) E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St) _)).
split;[rewrite G;exact Kb|].
split;[change(w2n heap_limit)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(readable_target_frame bs tx msg fence first s h ev E Target)
as(p & value & P & C & KeyAt & _).
unfold gas_cell in P,C;rewrite Mem in P,C;unfold gas_cell in Ptr,Cell.
rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
unfold gas_cell;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(cache_placed_eq s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))as Visit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Visit)as(other & Bo & Sk).
assert(C:code s=guest_table)by exact(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
rewrite(dispatch_block_same s u _ C Visit),Bs in Bo;injection Bo as <-;exact Sk.
- split;[exact Safe|].
split;[unfold gas_cell;rewrite Mem;exact Ptr|].
split;[unfold gas_cell;rewrite Mem;exact Cell|].
exact(conj(readable_block_frame s h bs target E Key)(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.

Definition store_driver_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
store_cache_head s bs pl rows n bo arr tx log builder msg fence first /\

forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz81.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(created_key h bs tx msg fence first target ->created_key x bs tx msg fence first target) /\
guarded_input x bs pl rows n bo arr tx log builder msg fence first kb Gd /\
preserves_reservations h x bs tx msg fence first.

Definition joint_store_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
store_read_seed start h msg /\
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz81.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_layout(set_locals ls(dec_clock x))msg /\
(forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
preserves_reservations s (set_locals ls(dec_clock x)) bs tx msg fence first ->
forall prior address lo items,Gd address items ->
floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
setter_region (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb watch) ->
receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Lemma ordinary_store_duties {F}(start:state 64 F) lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
joint_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
store_handler_duties start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read & Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.

Theorem dispatch_store_duties input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
mapped s ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
joint_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L (Seed & Write) h At Frame.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At Frame Ev Warm Core Target Seed)as(Read & kb & cm & target & Fr & Name & Kb & Fit & Safe & Ptr & Cell & Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry & (Indexes & prior & address & lo & items & OK & Data) & Pass).
assert(Rows:setter_input x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(located_write_entry h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:separated_block_account_key bs target \/created_key x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(setter_at_call input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb
D (Qze3.reached_trans _ _ _ _ _ _ Site At) U P Low B L Lex Here En Body Qx Rows)as(Mode & Ready).
destruct(receipt_write_entry h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first
Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary & Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(preserve_reservations_trans s h _ bs tx msg fence first (preserve_reservations_frame s h _ _ _ _ _ Frame) _).
exact(preserve_reservations_trans h x _ bs tx msg fence first Pass (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl)).
Qed.
End Qz249b.

Module Qz249c.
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
Import Qzd65 Qz20b4 Qz156a Qz1386 Qz184e Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz159.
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
End Qz249c.

Module Qz249d.
Import Qz247b.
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
Import Qz229a Qz249c Qz20b4 Qz182f Qz6aa Qz184e Qzd52 Qz1ba Qz1322 Qz1321 Qz249a Qz5 Qz6a5 Qz159 Qz4f.
Import Qz21de Qz4a Qzed2 Qzd4 Qzd60 Qz8c5 Qz670 Qzc08.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem setter_after_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb (origin:setter_origin F) stop prior address lo items hp old fresh warm:
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
heap_ptr_at t stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n stop) ->
snd origin address items ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall a,log_row_cell bs tx msg log (items++(old++fresh)++warm)a ->memory t a=memory s a) ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin) /\
call_records s t tx msg /\
floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow
OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(emitter_rows_post s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items
Rows Lay After D B Names Bs Ts Frame P Al (conj Grow Limit))as Post.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r & b & len & I & Sg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_ & (_ & _ & _ & _ & _ & Rt & _) & _).
pose proof Lay as(_ & _ & Max & _ & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & Group & _).
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold gas_cell;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros ((Ix & _) & Q).
split.
- split.
+ destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false
(Build_record_table 8 20 24 32) a Lay (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow D B Keep)as(As & Ar).
destruct(layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true
_ b Lay Bin ltac:(change(72+8<=80);lia) Sb Rb Grow D B Keep)as(Bs' & Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+ exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(setter_mode_keep s t bs tx msg fence first origin
(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay P Al (conj Grow Limit) Bs Ts D B Keep) Q).
Qed.
End Qz249d.

Module Qz249e.
Import Qz247b.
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
Import Qz1c12 Qz1c09 Qz1f31 Qz1ef7 Qz1ef5 Qz20ef Qz2f2 Qz17c Qz1eed Qz450 Qz1850 Qz1a9 Qz23 Qz455 Qz1321 Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qz11c8 Qz2334 Qz2496 Qzc54 Qze3 Qze99 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159.
Import Qz22f1 Qz21ab.
Import Qz44f Qz20b4 Qz184e Qzd52 Qz1ba Qz2497 Qz249d Qz249a Qz4f.
Import Qz21de.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

(* Use the actual storage members, since an arbitrary extension could
   also list tables whose contents are changed by the witness lookup. *)
Definition separated_setter_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item (Gd:row_guard) :=
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) /\
exists prior address lo inner,Gd address inner /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
forall r,List.In r inner ->apart_from(instance_segments item)r.

Definition setter_read_segments bs tx msg log tables b len :=
read_segments bs tx msg tables b len \/ (b=log /\len=journal_bytes).

Theorem setter_after_mark input ctxt s0 fuel sys s t lower ws item kb (target:setter_origin HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
live_cache s ws item ->reader_ready s ws ->
(exists prior address lo inner hp old fresh warm,snd target address inner /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
apart_from(setter_read_segments bs tx msg log(inner++(old++fresh)++warm))item) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb target ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target) /\
call_records s t tx msg /\
(forall next,live_cache t ws next ->
separated_setter_rows t bs pl rows n bo arr tx log builder msg fence first kb next (snd target)).
Proof.
intros D start Sys At U P Work WS Before After (h & Ptr & _ & _ & Min & WC) Reader
(prior & address & lo & inner & hp & old & fresh & warm & OK & Rows & Lay & Clear) Run Time.
set(tables:=inner++(old++fresh)++warm)in *.
set(X:=setter_read_segments bs tx msg log tables)in *.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _).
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
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & Away & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0088.Qz1ef7.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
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
destruct(setter_after_read s t bs pl rows n bo arr tx log builder msg fence first kb target stop
prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al (proj2 Span)
ltac:(intros h0 P0;unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-;exact(proj1 Span))
OK Rows Lay Cells)as(Post & Records & RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:live_cache t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log journal_bytes b len (or_intror(conj eq_refl eq_refl)) Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End Qz249e.

Module Qz249f.
Import Qz247b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0d Qz1c13 Qz1f13 Qz1cfe Qz22ee Qz212c Qz2287 Qz212f Qz2130 Qz1c32 Qz1c46 Qz1f17 Qz3 Qz2b5 Qzf18 Qz1531 Qz184e Qzde Qz11ff Qzd52 Qz1454 Qzf21 Qz18 Qzdf7 Qz2ac Qz31e Qz54 Qz249e Qz22ef Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem rows_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (Gd:row_guard):
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
forall x site args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
separated_setter_rows (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After (Log & prior & address & lo & items & OK & Rows & Sep) x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
floored_rows u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z E (Name & R);split.
- rewrite(f_equal (@globals 64 _) E:globals z=globals u);exact Name.
- exact(rows_frame_step u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Ru).
apply(Move z (state_frame z) eq_refl).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(prefix_effect h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E (All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+ refine(operand_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After (conj G(conj D(conj B _))) Ru).
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);change scratchStart with (w2n heap_limit) in H;lia.
+ exact(evm_buffer_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia) Before After G D B Early Ru).
+ exact(key_buffer_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order) Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) u q argv Visit Call)as(_ & Cu & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls0(dec_clock u))in *.
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ ProofBatch0096.Qz2287.warm_ev en z _ (proj1 Mu) Run)E)|].
destruct(proj1(readable_storage_warm_trace en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Run))
as(e & t & top & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & Exit).
pose proof(key_buffer_rows u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order) Gap After G D B W Ru)as Re.
exact(rows_frame_step t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit
(warm_query_rows e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top (block_key_address bs) (n2w 1) rv
Me After Re (or_intror Slot) Tr H (or_intror Q) T K V Body)). }
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl (conj Ev Rows)) Whole Lex Here)as(End & _).
exact(proj2(Move (state_frame x) (set_locals ls(dec_clock x)) eq_refl End)).
Qed.
End Qz249f.

Module Qz24a0.
Import Qz247b.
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
Import Qz1c09 Qz1c13 Qz20ef Qz184e Qz1a9 Qzd52 Qzdf7 Qz5d5 Qz1067 Qz81 Qz11c8 Qz249e Qz22f1 Qz249a Qz5 Qz670 Qzc08 Qz1e.
Import Qz21de.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem setter_after_mark_separated input ctxt s0 fuel sys s t lower ws item kb (target:setter_origin HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->reader_ready s ws ->storage_key_order bs tx ->
separated_setter_rows s bs pl rows n bo arr tx log builder msg fence first kb item (snd target) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb target ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target) /\
call_records s t tx msg /\
(forall next,live_cache t ws next ->
separated_setter_rows t bs pl rows n bo arr tx log builder msg fence first kb next (snd target)).
Proof.
intros D start Sys At U P Work WS Before After (Live & _ & _ & hp & old & fresh & warm & Lay & Sep)
Loc Reader Order (Log & prior & address & lo & inner & OK & Rows & Inner) Run Time.
refine(setter_after_mark input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret
D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)] Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+ exact(apart_instances item r (Inner r In) b len c k Sg Seg).
+ destruct(Sep r In c k b len (or_intror Seg) Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End Qz24a0.

Module Qz24a1.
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
Import Qz182c Qz182f Qz1ef7 Qz1ef5 Qz8b7 Qz2f2 Qz3 Qz17c Qz450 Qz1c05 Qz1850 Qz16b5 Qz44f Qz184e Qz23 Qzd52 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qzc54 Qze3 Qz5 Qz670 Qz1e Qz1073 Qz1ef6 Qz1077 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qz17c.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
storage_witness_keys=true.
Proof. vm_compute; reflexivity. Qed.
Theorem storage_witness_reservations input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=journal_bytes)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay
P Al' Span (Names _ (or_introl eq_refl)) (Names _ (or_intror(or_introl eq_refl))) D Byte _).
intros a Hit.
assert(I:storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a).
{ destruct Hit as[C|[C|[C|(r & b & len & Rw & Sg & C)]]];[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,os,fs,ws;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror Rw)))). }
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os0 & fs0 & ws0 & Data);left;exists h,os0,fs0,ws0,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os0 & fs0 & ws0 & Data);left;exists h,os0,fs0,ws0,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.
End Qz24a1.

Module Qz24a2.
Import Qz8e9 Qz927.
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
Import Qz1f0d Qz1c13 Qz21de Qz2219 Qz1f38 Qz2280 Qz20f7 Qz20d7 Qz2109 Qz182c Qz20f6 Qz22ec Qz2494 Qz2304 Qz182f Qz184b Qz1f31 Qz1f21 Qz1c32 Qz1f1e Qz2106 Qz2108 Qz1ef7 Qz24a1 Qz185d Qz8b7 Qz3 Qz2b5 Qz1 Qz1388 Qz44f Qz184e Qzde Qz23 Qzd52 Qze2e Qz18 Qzdf7 Qz2ac Qz5d5 Qz36e Qze93 Qz1067 Qz630 Qz81 Qz8b8 Qz11c8 Qzf19 Qz54 Qz12c5 Qze3 Qze97 Qz5 Qzc08 Qz1e Qz8f2 Qz1f29 Qz6ac Qz159 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem readable_original_read_joint {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->
(forall before last,reached original c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last /\R last) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->G t /\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Move c t Frame(conj Gc Rc)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(Move done_ t Exit).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem readable_beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(readable_original_read_joint head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_joint input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib) _ _ Read End).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.

Theorem readable_original_read_reservations {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->
(forall before last,reached original c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->preserves_reservations before last bs tx msg fence first) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->preserves_reservations c t bs tx msg fence first.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(preserve_reservations_frame c t bs tx msg fence first Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(preserve_reservations_trans c mark t bs tx msg fence first (preserve_reservations_frame c mark bs tx msg fence first Entry)).
apply(preserve_reservations_trans mark marked t bs tx msg fence first
(readable_storage_block_reservations head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)).
apply(preserve_reservations_trans marked before t bs tx msg fence first (preserve_reservations_frame marked before bs tx msg fence first Next)).
refine(preserve_reservations_trans before done_ t bs tx msg fence first _ (preserve_reservations_frame done_ t bs tx msg fence first Exit)).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem readable_original_reservations input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->preserves_reservations c t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(readable_original_read_reservations head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_reservations input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.

Theorem readable_linked_original_read input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
has_word c(strlit "addr")addr ->readable_block c bs addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
call_records c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 Mc) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(call_records_frame c t tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) Mm K Write)as Ck.
assert(Rk:runtime_message_tables marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
refine(call_records_trans c mark t tx msg (call_records_frame c mark tx msg Entry) _).
refine(call_records_trans mark marked t tx msg (call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first value
(runtime_msg_state_frame c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry R) Rk Mm Write) _).
refine(call_records_trans marked before t tx msg (call_records_frame marked before tx msg Next) _).
refine(call_records_trans before done_ t tx msg _ (call_records_frame done_ t tx msg Exit)).
refine(linked_read_witness input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v
D Sys (reached_trans _ _ _ _ _ _ At AtWitness) U Pair Sponge PL Order Work
(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gap Read _).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.

Theorem readable_original_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->
cache_placed c ws bs ->cache_locations pl bs msg item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
forall base:word 64,(forall x,reached original c after_storage_mark x ->
exists h,heap_ptr_at x h /\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- split;[exact(cache_placed_eq c t ws bs Frame Placed)|].
exists item;exact(conj(cache_frame_eq c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear)))).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite (f_equal (@memory 64 _) Next:memory before=memory marked), (Slab ptr L H).
rewrite (f_equal (@memory 64 _) Entry:memory mark=memory c);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
pose proof(cache_placed_slab c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Keep a ltac:(lia) H))as Pb.
destruct(storage_cache_placed_post input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nib) (NibOrder nib Nib) Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd & next & Cn & Sn & Locations & Carry).
split;[exact(cache_placed_eq done_ t ws bs Exit Pd)|].
exists next;split;[exact(cache_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)|split;[exact Sn|split;[exact Locations|]]].
intros base Reach X Clear Fit.
destruct(Reach before AtWitness)as(top & Pt & Growth).
apply(Carry top Pt X Clear);intros b z U0;specialize(Fit b z U0);lia.
Qed.

Theorem readable_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->
reached main sys after_storage_mark before ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
- exact(storage_suffix_above input ctxt s0 k sys before hp lower ws item done_ v top (w2n ev) bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr (proj1 Fr) Bound Read End).
Qed.

Theorem readable_original_storage_stack input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->
reached main sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
refine(readable_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) _
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) K Write Next Read ltac:(lia)).
exact(rt_same c mark _ _ _ _ _ _ _ _ _ _ _ _ R (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry)).
Qed.

Theorem readable_marked_storage_word input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->
reached main sys after_storage_mark before ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
scratch_value sp(globals mark) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->mapped mark ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block mark bs addr ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
state_frame before=state_frame marked ->
evaluate(after_storage_mark,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
memory done_ watch=memory mark watch.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Ptr High Bound Mk Tk Cache Key K Write Next Read End.
assert(PtrB:scratch_value sp(globals before)).
{ rewrite(f_equal (@globals 64 _) Next:globals before=globals marked).
unfold scratch_value,scratch_key.
rewrite(full_globals_sound (strlit "scratch_ptr") _ (@checked_keys_sound HostMemory (strlit "scratch_ptr"))
(function_body guestFn_record_pre_state_read) ltac:(vm_compute;reflexivity) mark marked _ (proj1 Mk) Write).
exact Ptr. }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
rewrite(storage_suffix_above input ctxt s0 k sys before hp lower ws item done_ v sp (w2n watch) bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit PtrB High Bound Read End watch (N.le_refl _)).
rewrite(f_equal (@memory 64 _) Next:memory before=memory marked).
exact(block_read_mark_high mark marked bs pl rows n bo arr tx log builder msg fence first value Tk Mk Write watch High).
Qed.

Theorem readable_original_storage_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->
reached main sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
scratch_value sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- now rewrite(f_equal (@memory 64 _) Frame:memory t=memory c).
- rewrite(f_equal (@memory 64 _) Exit:memory t=memory done_),<-(f_equal (@memory 64 _) Entry:memory mark=memory c).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(readable_marked_storage_word input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb sp watch D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit
ltac:(rewrite(f_equal (@globals 64 _) Entry:globals mark=globals c);exact Ptr) High Below (path_mapped _ _ _ _ M AtMark) _
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) K Write Next Read ltac:(lia)).
exact(rt_same c mark _ _ _ _ _ _ _ _ _ _ _ _ R (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry)).
Qed.
End Qz24a2.

Module Qz24a3.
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
Import Qzd65 Qz1f1a Qz1f0a Qz1f0d Qz1c13 Qz1f12 Qz1f13 Qz1c31 Qz1cfe Qz1f11 Qz182c Qz22ec Qz1c14 Qz184b Qz1d0d Qz1c15 Qz1c32 Qz1c46 Qz1c24 Qz1f16 Qz1f17 Qz8b7 Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qz2b5 Qzf18 Qz16a Qz1388 Qz1531 Qz1387 Qz138a Qz184e Qz4a Qzde Qz11ff Qzd52 Qzf20 Qz1454 Qzf21 Qz18 Qz177b Qzdf7 Qzdf2 Qz1765 Qz9d Qz67 Qz2ac Qz18e Qz40 Qzd5d Qz31e Qz81 Qz54 Qz6f5 Qzefe Qze97 Qz5 Qz670 Qzc08 Qz1010 Qz8f2 Qz6ac Qz1530 Qz6a5 Qzf83 Qzc06 Qz129f Qz8f Qz4f.
Import Qz137b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Lemma readable_storage_warm_preserves {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\
G t /\R t /\
(forall addr,readable_block c bs addr ->readable_block t bs addr) /\
forall ws cache kb,cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(rows_frame_step z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(gas_cell e msg 160=Word(table_address b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Q:supported_set_key(table_address b)(array_order(table_arrays_at b))(array_capacity(table_arrays_at b))
(block_key_address bs)hp(table_bytes b)).
{ destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(state_frame (leave_local c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
change(memory u2 ptr=memory c ptr).
rewrite(reusable_set_segment e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(apart_as_segments _ _)Sep _ _ Own) ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(beacon_warm_catalog head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge
Before Low ltac:(lia) ltac:(lia) (or_intror Field) Tb2 Hp Q T K V Run2).
- split;[|split].
+ apply(rows_frame_step u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(warm_set_rows e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry
(or_intror Field) Tb2 Hp Q T K V Run2).
+ intros addr Key.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
apply(readable_block_frame u2 _ bs addr Final).
exact(warm_readable_block e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (readable_block_frame z1 e bs addr eq_refl Kz) Me T K V Run2).
+ intros ws cache kb Prefix.
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix) Order G1 D1 B1 U1)as Cz.
apply(cache_frame_eq u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(cache_supported_set e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(cache_frame_eq z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl)) Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma readable_evm_catalog (s t:state 64 F)(kb:word 64):
mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(beacon_key_buffer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32
M Pair RM Low ltac:(lia) L ltac:(lia) ltac:(left;lia) _ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply W;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_ [_ [_ [[_ Key] _]]]]];try rewrite frame_slot_offset by lia;try lia.
specialize(Key kb KH);lia.
Qed.


(* Before the cold update, the handler touches either the frame, the
   32-byte EVM operand buffer or the 52-byte composite storage key. *)
Lemma readable_sload_buffer_step (x y:state 64 F)prior kbuf address lo items (kb:word 64):
let builder:=BuilderKeyBuffer buf in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped x ->G x ->R x ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
G y /\R y /\
(forall addr,readable_block x bs addr ->readable_block y bs addr) /\
forall ws cache,cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n heap_limit ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y /\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M
(conj Gl(conj D(conj B H))) Gx).
- exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After
(conj Gl(conj D(conj B H))) Rx).
- exact(readable_evm_catalog x y kb M Gx PL KH K88 ltac:(lia) Before ltac:(lia) O BA Low Gl D B H).
- exact(evm_buffer_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)
Before After Gl D B H Rx).
- exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia) O BA Low Gl D B H).
- exact(key_buffer_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(sload_readable_block x y bs pl rows n bo arr tx log builder msg fence first addr kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
K88 ltac:(lia) Order Gl D B W).
- intros ws cache C;exact(cache_prefix_frame x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia) Order Gl D B W).
Qed.
End Getter.

Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem readable_sload_prelude_call {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
Qz81.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
G x ->R x ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y /\R y /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\
(forall addr,readable_block x bs addr ->readable_block y bs addr) /\
forall ws cache,cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
destruct(readable_storage_warm_preserves head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Run)
as(Warm & Gy & Ry & Key & Cache).
split.
- exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia) Up)|split]]].
+ intros addr K;exact(Key addr(readable_block_frame x c bs addr eq_refl K)).
+ intros ws cache K;exact(Cache ws cache kb(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(pose proof(w2n_lt log);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1387.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W);split;[now rewrite Gl|].
destruct(readable_sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy & Ry & Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.

Theorem readable_sload_prelude {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=storage_phrase /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,readable_block h bs addr ->readable_block u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (E & Gu & Ru & Sl & Cu & K).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(rows_frame_step u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(readable_block_frame u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj (fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:lexical_frame_calls (function_body guestFn_op_sload) h P before_storage_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Gu & Ru & Sl & Cu & K).
destruct(readable_sload_prelude_call head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low
Visit Call Allowed En Run E (All q u Visit) Gu Ru)as(Ez & Gz & Rz & Wz & Kz & Cz).
apply(Move z (state_frame z) eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite (Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(sload_before_get h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Calls At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(_ & Gx & Rx & Sl & Cx & Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End Qz24a3.

Module Qz24a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0d Qz1c13 Qz21de Qz1453 Qz2284 Qz182c Qz22ec Qz24a3 Qz22ee Qz184b Qz212c Qz212f Qz2130 Qz1c32 Qz2132 Qz8b7 Qz3 Qz2b5 Qzf18 Qz1218 Qz1383 Qz1531 Qz184e Qzde Qz11ff Qzd52 Qz1454 Qzf21 Qz18 Qzdf7 Qz1765 Qz9d Qz2ac Qz31e Qz81 Qz129a Qzf19 Qz54 Qz55 Qze97 Qz5 Qz1010 Qz8f2 Qz6ac Qz129f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem readable_sstore_prelude_sites {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=original_phrase) /\
(forall x site args body ls rt v z,lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
Qz81.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->(G z /\R z) /\(read_indexes x bs tx ->read_indexes z bs tx) /\
(exists c d,linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev c d)).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,readable_block h bs addr ->readable_block u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (Sl & E & Gu & Ru & Cu & K).
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(rows_frame_step u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(readable_block_frame u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj Gh(conj Rh(conj Ch(fun addr A=>A)))))]).
set(Q:=fun u:state 64 F=>P u /\exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(PrefixSlab:forall (u z:state 64 F),
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~sstore_stack_cells ev ptr ->memory z ptr=memory u ptr) \/
unchanged_around_bytes u z(w2n kb)32 \/unchanged_around_bytes u z(w2n(block_key_address bs))52) ->
forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior [S|[W|W]] ptr L H;rewrite <-(Prior ptr L H).
- apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ (state_frame u) u eq_refl Pre)as((Sl & E & Gu & Ru & Cu & K) & c & d & Lu).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(readable_sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply(MoveQ z (state_frame z) eq_refl).
split;[split;[exact(PrefixSlab u z Sl Eff)|]|];[exact(conj(eq_trans(f_equal (fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))))|].
pose proof Rz as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
exact(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(Sl & E & Gu & Ru & Cu & K).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Prefix En Run E (All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(readable_sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
+ destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
+ apply(Move z (state_frame z) eq_refl).
split;[exact(PrefixSlab u z Sl Eff)|].
split;[rewrite Gl;exact E|exact(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))) ].
- apply bool_decide_spec in Warm;subst f.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as(_ & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(readable_storage_warm_preserves head en z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u en eq_refl Gu)
(rows_frame_step u en bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru) Run)
as(Wz & Gz & Rz & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
split;[intros ptr Lp Up;rewrite (Wz ptr ltac:(lia) Up);exact(Sl ptr Lp Up)|].
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev en z _ (proj1 Mu) Run)E)|].
split;[exact Gz|split;[exact Rz|split]].
+ exact(Cz ws cache kb(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)).
+ intros addr A;exact(Kz addr(readable_block_frame u en bs addr eq_refl(K addr A))). }
split.
2:{ intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u (strlit "warm_storage_key") argv bdy ls rt Visit Call eq_refl En z v Run (proj1 Ready))as Post.
destruct(Move (state_frame z) z eq_refl Post)as(_ & _ & Gz & Rz & _).
split;[exact(conj Gz Rz)|split].
2:{ exact(proj2(MoveQ (state_frame u) u eq_refl Ready)). }
intros Iu.
destruct(MoveQ (state_frame u) u eq_refl Ready)as((_ & E & _) & c & d & Tables & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
exact(warm_storage_indexes en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mu Fr E
(All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(runtime_msg_state_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables)
(read_indexes_state_frame u en bs tx eq_refl Iu) Run). }
intros x site args At Here.
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Whole At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(Sl & _ & Gx & Rx & Cx & Kx).
split;[exact Sl|].
exact(conj Gx(conj Rx(conj Cx(conj Kx Shape)))).
Qed.

Theorem readable_sstore_prelude {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=original_phrase.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
exact(proj1(readable_sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch) x site args).
Qed.

Theorem readable_sstore_before_records {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order h msg ->transaction_fields_after_record h tx ->
(forall x site args,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
call_records h x tx msg /\message_warm_order x msg /\transaction_fields_after_record x tx /\
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=original_phrase) /\
(forall x site args body ls rt v z,lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
Qz81.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->call_records h z tx msg) /\
(forall x site f args body ls rt v z,lreach opcode h site x ->calls_here site f args ->
(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
call_records h z tx msg /\globals z=globals x).
Proof.
intros M Links Ev Fr Kb K88 Kpl Order PL All Ch Wh Fh.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\call_records h u tx msg /\
message_warm_order u msg /\transaction_fields_after_record u tx /\cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,readable_block h bs addr ->readable_block u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (E & R & W & Fld & Cu & K).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(call_records_trans h u z tx msg R(call_records_frame u z tx msg Eq))|].
split;[change(message_warm_order(state_frame z)msg);rewrite Eq;exact W|].
split;[change(transaction_fields_after_record(state_frame z)tx);rewrite Eq;exact Fld|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(readable_block_frame u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(call_records_frame h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
set(Q:=fun u:state 64 F=>P u /\exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->calls_here q f argv ->
prefix_call f=true ->Qz81.entry_call u f argv bdy ls rt ->
evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->
P z /\(forall c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d ->
exists c' d',linked_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run (E & R & W & Fld & Cu & K).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(readable_storage_buffer_records u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu W Fld Gl D B)
as(Rz & Wz & Fz & Kz & Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split.
+ exact(conj(eq_trans(f_equal (fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(call_records_trans h u z tx msg R Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))).
+ intros c d Lu.
assert(Tables:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
exact(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ (state_frame u) u eq_refl Pre)as(Pu & c & d & Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz & Lz).
exact(MoveQ z (state_frame z) eq_refl(conj Pz(Lz c d Lu))). }
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move (state_frame u) u eq_refl Pre)as Pu.
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z (state_frame z) eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(E & R & W & Fld & Cu & K).
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as(_ & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(readable_storage_warm_records en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) W Fld Run)
as(Rz & Wz & Fz & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev en z _ (proj1 Mu) Run)E)|].
refine(conj(call_records_trans h u z tx msg R (call_records_trans u en z tx msg (call_records_frame u en tx msg eq_refl) Rz))
(conj Wz(conj Fz(conj Cz _)))).
intros addr A;exact(Kz addr(readable_block_frame u en bs addr eq_refl(K addr A))). }
split.
2:{ split.
2:{ intros u q f argv bdy ls rt v z Visit Call Kind En Run.
set(cut:=fun p=>forallb(fun stmt=>negb(is_call_to f stmt))(subs p)).
assert(Test:contextual_prefix_check (fun _=>false) cut prefix_call opcode=true).
{ unfold cut;destruct Kind as[->| ->];vm_compute;reflexivity. }
destruct(lexical_cut_sites opcode h Q (proj1 M) cut prefix_call Calls Test
(MoveQ h (state_frame h) eq_refl Qh) q u Visit)as[End|(p & y & Hit & Tail)].
2:{ exfalso;exact(ncall_reach _ _ _ _ _ _ Hit Tail Call). }
pose proof(proj1(MoveQ (state_frame u) u eq_refl End))as Pu.
assert(Allowed:prefix_call f=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as((_ & Post & _) & _).
split;[exact Post|].
exact(proj1(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb
Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run (proj1 Pu) (All q u Visit))). }
intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u (strlit "warm_storage_key") argv bdy ls rt Visit Call eq_refl En z v Run (proj1 Ready))as Post.
exact(proj1(proj2(Move (state_frame z) z eq_refl Post))). }
intros x site args At Here.
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Whole At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(_ & Rx & Wx & Fx & Cx & Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cx(conj Kx Shape))))).
Qed.
End Qz24a4.

Module Qz24a5.
Import Qz8e9 Qz927 Qzc08 Qz1ef7.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1f0d Qz1c13 Qz227b Qz1f11 Qz20d7 Qz182c Qz22ec Qz24a2 Qz24a4 Qz2494 Qz2304 Qz184b Qz2134 Qz1c32 Qz1f1e Qz2135 Qz105f Qz12af Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz184e Qzde Qz1281 Qzd52 Qze2e Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz630 Qz31e Qz81 Qz11c8 Qz129a Qz54 Qz203d Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz1f29 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Lemma readable_original_mark_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
readable_block s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
linked_block_index t bs.
Proof.
intros RM (h & r & H & Slot & Row & Size & [(High & Fit)|Low]) M Addr Run.
- assert(Index:linked_block_index s bs)by(exists h,r;auto).
rewrite Size in Fit.
exact(proj2(high_block_read_mark s t bs pl rows n bo arr tx log builder msg fence first key ret RM Index High Fit M Addr Run)).
- destruct(returning_block_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first key ret
M RM (ex_intro _ h(ex_intro _ r(conj H(conj Slot(conj Row(conj Size Low)))))) Addr Run)
as(_ & hp & item & P & S & R & W & _).
exists hp,item;auto.
Qed.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem readable_beacon_original_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->read_indexes c bs tx ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->read_indexes t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(read_indexes_state_frame c t bs tx Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(read_indexes_state_frame done_ t bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:read_indexes marked bs tx).
{ split.
- exact(block_mark_keeps_account_index mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(read_indexes_state_frame c mark bs tx Entry Idx)) Mk Write).
- exact(readable_original_mark_index mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(readable_block_frame c mark bs addr Entry Key) Mk K Write). }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(storage_witness_indexes input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End (read_indexes_state_frame marked before bs tx Next Ik)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.

Theorem readable_located_original_post input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz81.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(readable_beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(readable_beacon_original_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(read_indexes_state_frame x c bs tx eq_refl Ix) Run Time).
Qed.
End Qz24a5.

Module Qz24a6.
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
Import Qz215f Qz212c Qz2144 Qz212f Qz2130 Qz3e4 Qzde Qz1b3d Qz18 Qz247b Qz5 Qz6ac Qz54 Qz2ac.
Import Qz1 Qzd65 Qz1d0a Qz1f17 Qz2131 Qzd4 Qze97 Qzf0d Qzc08 Qzed2 Qz159 Qz6a5 Qzdf2 Qz1659 Qzebc Qz249a.
Import Qz2494 Qz24a5 Qz22ec Qz12af.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs addr ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready ((Ix & prior & address & lo & inner & OK & Rows) & Q) Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(conj(block_mark_keeps_account_index s t bs pl rows n bo arr tx log builder msg fence first rv Tables (proj1 Ix) M Run)
(readable_original_mark_index s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(readable_storage_block_rows s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv
M After Ready Rows Arg Run)).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(readable_storage_mark_owned s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End Qz24a6.

Module Qz24a7.
Import Qz247b.
Import Qz2495 Qz2336.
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
Import Qz1f0d Qz1c13 Qz227b Qz20d7 Qz2287 Qz212d Qz2134 Qz1f20 Qz105f Qzd4 Qz3 Qz1 Qz1a9 Qzde Qz1bef Qzf21 Qz18 Qzdf7 Qz1765 Qz185f Qz1c4f Qz2ac Qz1067 Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2333 Qz2334 Qz2302 Qz5 Qzc08 Qz1010 Qz8f2 Qz6ac Qz129f Qz4f.
Import Qz2491 Qz22ef Qz1f38 Qz20f7 Qze3 Qz670 Qz1f31 Qzc3d Qz2492 Qz2497 Qz8b8 Qz23 Qz5d5 Qz1e.
Import Qz22ec Qz2304.
Import Qz22f1.
Import Qz24a6 Qz24a0 Qz2494 Qz247a Qz249a Qz1c32 Qz182f Qz229a Qz129a Qzd52.
Import Qz21de Qz2219.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1f24 Qz1c11.

Import Qz249e Qze97.
Definition resumed_setter_cache {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws (Gd:row_guard):=
cache_placed x ws bs /\exists next,
cache_prefix x ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\
separated_setter_rows x bs pl rows n bo arr tx log builder msg fence first kb next Gd.

Lemma resumed_cache_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws (Gd:row_guard):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->state_frame y=state_frame x ->
resumed_setter_cache x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->
resumed_setter_cache y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E (Placed & next & C & Loc & Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact(cache_placed_eq x y ws bs E Placed)|].
exists next;refine(conj(cache_frame_eq x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.

Theorem setter_read_post input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(I c ->I t) /\call_records c t tx msg /\
(88<=w2n kb ->w2n kb+32<=w2n bs ->
(forall watch,cache_packet_word c msg watch ->cache_packet_word t msg watch) /\
resumed_setter_cache t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,state_frame y=state_frame x ->I x ->I y).
{ intros x y E ((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q). }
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
- split;[exact(Frame c t E)|split;[exact(call_records_frame c t tx msg E)|]].
intros _ _;split;[exact(cache_word_frame c t msg E)|]. apply(resumed_cache_frame c t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin) B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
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
assert(ClearB:separated_setter_rows before bs pl rows n bo arr tx log builder msg fence first kb item (snd origin)).
{
destruct Clear as(Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(rows_frame_step marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(readable_storage_block_rows mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val
Mm L Rk (rows_frame_step c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows) A Write)).
}
destruct(setter_after_mark_separated input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v
D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance & Records & Sep).
split.
+ intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk
(Frame c mark Entry Init) A Write).
+ split.
1:{ refine(call_records_trans c mark t tx msg (call_records_frame c mark tx msg Entry) _).
refine(call_records_trans mark marked t tx msg (call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write) _).
- destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- exact(call_records_trans marked before t tx msg (call_records_frame marked before tx msg Next)
(call_records_trans before done_ t tx msg Records (call_records_frame done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live & Gap & KB0 & hp & o & f & w & Lay & Apart).
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & _).
destruct(dispatch_resume_prefix input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
hp o f w v D Sys Path U P Work ltac:(lia) Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)
as(Through & next & Gaps & Place & Prefix).
split.
{ intros watch W.
refine(cache_word_frame done_ t msg Exit watch (Through watch (cache_word_frame marked before msg Next watch _))).
exact(cache_word_mark mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
Mm Rk A Write (cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
Ck watch (cache_word_frame c mark msg Entry watch W)). }
apply(resumed_cache_frame done_ t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin) B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(cache_placed_slab c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory c).
Qed.

Theorem setter_read_suffix input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(setter_read_post input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut) Init).
Qed.

Theorem setter_original input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(setter_read_suffix input ctxt s0 k lower sys (function_body guestFn_get_storage_original) c t
bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear (or_introl eq_refl)).
Qed.
End Qz24a7.

Module Qz24a8.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qz1574 Qz1575 Qz1572 Qz182d Qzd4 Qz1 Qz18 Qzdf7 Qz54 Qzed2 Qzf0d Qz5 Qz670 Qzc08 Qz8f2 Qz16da Qz6a5 Qz159 Qz129f Qzd60 Qz129d Qz8c5 Qzebc.
Import Qz19a8 Qz1f20 Qz1c13 Qz1f0d Qze97 Qzd65 Qzdef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma linked_storage_mark {F}(s t:state 64 F)bs tx msg fence first (O:word 64->N->Prop):
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first O ->
O(block_key_address bs)64 ->linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
storage_key_order bs tx ->has_word s(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first O /\
(forall b len a,O b len ->contained_word b len a ->memory t a=memory s a) /\
(forall ws cache kb pl rows n bo arr log builder,
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer (h & q & P & Q & R) Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & Slot & Width & _).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(gas_cell s tx 24=Word(table_address item))in Read.
change(gas_cell s tx 24=Word(table_address q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(reusable_address_unique s h hp q item (proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists hp,item;split;[change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(truncate_row_frame s en hp item Entry R)|]].
right;unfold key.
refine(allocated_region_supplies_resident_query hp item (block_key_address bs) 8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width (-> & ->) Seg;exact(proj2(proj1 Group item In) _ _ _ _ Buffer Seg). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark (linked_mark_support _ _ _ _ Query) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(cache_frame_eq fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(cache_read_set en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
Mark (linked_mark_support _ _ _ _ Query) Me T Key V Body). }
intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End Qz24a8.

Module Qz24a9.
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
Import Qz8c3 Qzd65 Qz184c Qz185b Qz184f Qz1861 Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz18 Qzdf7 Qz24a8 Qz1829 Qz5 Qz670 Qzc08 Qz8f2 Qz6a5 Qz134c Qz129f Qz129d Qz8c5.
Import Qzdef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_storage_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
set(key:=block_key_address bs).
destruct(linked_storage_mark s t bs tx msg fence first O BsR TxR MsgR M Tables (or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) Links Order K Run)as(Own & Keep & _).
destruct(checked_success_heap_growth (mark_read_call 24 "k") s t hp None ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(tx_mark_mutable s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl)) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_mark_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz24a9.

Module Qz24aa.
Import Qz247b.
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
Import Qz8c3 Qzd65 Qz229a Qz182f Qz2132 Qz1 Qzd52 Qz18 Qzdf7 Qz249a Qz24a8 Qz24a9 Qz1659 Qz5 Qz8f2 Qz6a5 Qz129f Qz129d.
Import Qzdef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_transaction_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links ((Ix & prior & address & lo & inner & OK & Rows) & Q) Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(transaction_storage_indexes s t bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Tables Ix M Arg Run).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(linked_storage_rows s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner
M After Order Links Rows Arg Run).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(linked_storage_mark s t bs tx msg fence first O BsR TxR MsgR M Joined (or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) Links Order Arg Run)).
Qed.
End Qz24aa.

Module Qz24ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz1f1a Qz1f0d Qz1c13 Qz1f38 Qz227c Qz227d Qz20f7 Qz22ec Qz1c46 Qz1c11 Qz1f3a Qz1c0f Qzd4 Qz3 Qz1385 Qz1 Qz150 Qz16a Qz1388 Qz1531 Qz4a Qz11ff Qzd52 Qz18 Qzdf7 Qz9d Qz54 Qz24a0 Qz249a Qz247b Qz24a8 Qz24a9 Qz24aa Qz5 Qz670 Qz1010 Qz8f2 Qz6ac Qz1530 Qz6a5 Qz129f Qz8c5 Qz8f.
Import Qz249e.
Import Qzdef.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem setter_current_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb target in
let Clear:=fun x=>separated_setter_rows x bs pl rows n bo arr tx log builder msg fence first kb cache (snd target) in
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
I c ->Clear c ->88<=w2n ws ->cache_placed c ws bs ->
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\
cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
cache_placed mid ws bs /\I mid /\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_ & old & base & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Rc0 & _) & _)).
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
* refine(setter_transaction_mark x1 mid bs pl rows n bo arr tx log builder msg fence first kb target
Mx After Order (proj1 Lx) _ (bind_same _ _ _) Mark).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target c x1
Low Room Order Gap After G1 D1 B1 (or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
* destruct SepRows as(Log & prior & address & floor & items & OK & Rows & Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(linked_storage_rows x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items
Mx After Order (proj1 Lx)
(key_buffer_rows c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items
(proj1 Order) Gap After G1 D1 B1 Buf Rows) (bind_same _ _ _) Mark).
Qed.
End Qz24ab.

Module Qz24ac.
Import Qz247b.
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
Import Qz1c13 Qz229a Qz1f38 Qz22ec Qz182f Qz1c32 Qz1c11 Qz1f3a Qz1 Qz1a9 Qz23 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qz54 Qz22f1 Qz24a0 Qz24a7 Qz249a Qz24ab Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz129f.
Import Qz249e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_current input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->88<=w2n ws ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
remaining_links c tx ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,state_frame y=state_frame x ->I x ->I y).
{ intros x y E ((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q). }
destruct(setter_current_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin
Low Room Gap L Init Clear Min Placed (path_mapped _ _ _ _ Ms At) Addr Sk Order Links Cache Key Run)
as(mid & last & Visit & End & Close & A & Readable & Cm & Pm & Im & Sep).
apply(Frame last t Close).
exact(setter_read_suffix input ctxt s0 k lower sys read_storage_suffix mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys (Qze3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))
U P Work WS B L Cm Pm Loc Order Readable A Im Sep (or_intror eq_refl) End Cut).
Qed.
End Qz24ac.

Module Qz24ad.
Import Qz247b.
Import Qz2495 Qz2336.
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
Import Qz133c Qz1f0d Qz1c13 Qz1f38 Qz20f7 Qz22ec Qz22eb Qz1f31 Qzd4 Qz3 Qz1d10 Qz1eef Qz1a9 Qz8b1 Qz1aad Qz12bc Qz1bef Qzf26 Qz1765 Qz248f Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2498 Qz2333 Qze3 Qz5 Qz1010 Qz1e Qz129f.
Import Qz22f1 Qz2479 Qz229a Qz227b Qz44f Qzd52 Qz18 Qzde Qz4f Qz2ac.
Import Qz1ebf Qz5d5 Qz247a Qz228a.
Import Qz2499 Qz6ac Qz8f2 Qz215b Qz1c32 Qz249a Qz249b Qz129a Qz184e Qz8b8 Qz1aac.
Import Qz22ef Qz21de Qz1f3a.
Open Scope N_scope.
Import Qz1 Qz24ac Qz1c11 Qz1f3a Qz11ff.
Import Qz24a7 Qz24a0 Qz249e Qz247b Qz105f Qz1c5b Qz2258 Qz1860 Qzed2 Qzc08 Qz212d Qz2134 Qzf21 Qzdf7 Qz227b Qz212c.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma setter_readable {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target (Gd:row_guard):
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb (dispatchOrigin,target,Gd) ->
readable_block s bs target.
Proof.
intros ((Reads & prior & address & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _)) & _ & Key).
destruct Key as[Sep|Created].
+ assert(Q:lookup_key s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target s bs target hp H Al (proj2(key_facts_of_lookup s bs tx target Reads Q)))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique s h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+ destruct(proj2(created_key_reads s bs tx msg fence first target Created Reads))
as(h & r & H & Slot & Row & Size & Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.

Theorem current_cache_from_original input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
(forall u p ol ort v z,lreach opcode h original_phrase u ->
Qz81.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->
separated_setter_rows (set_locals ol(dec_clock u)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->
lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
body=read_storage_body /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
remaining_links (set_locals ls(dec_clock x)) tx /\
(forall watch,(forall u ol,lreach opcode h original_phrase u ->
cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch) /\
resumed_setter_cache (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(sstore_current_site h x site args Lex Call)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args body ls rt (lreach_code _ _ _ _ (proj1 M)Lex) Tx Call En)as(-> & Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:state_frame(set_locals ls(dec_clock x))=state_frame z)by(rewrite Resume;reflexivity).
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u original_phrase read_args Visit Called)as(_ & _ & _ & _ & Earlier).
destruct(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target original_phrase read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> & Pc & C & K & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(setter_read_post input ctxt s0 k lower sys (function_body guestFn_get_storage_original)
(set_locals ol(dec_clock u)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache value
D Sys (Qze3.reached_trans _ _ _ _ _ _ At Hit) U P Work WS B L C Pc Loc Order K Addr
(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl) Read Cut))as(OriginalRecords & Cached).
split.
- exact(proj2(call_records_frame z (set_locals ls(dec_clock x)) tx msg E)
(proj2 OriginalRecords(proj2(call_records_frame u (set_locals ol(dec_clock u)) tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move & After).
split;[|exact(resumed_cache_frame z (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(cache_word_frame z _ msg E watch (Move watch (Before u ol Visit))).
Qed.
End Qz24ad.

Module Qz24ae.
Import Qz247b.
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
Import Qz133c Qz1f0d Qz1c13 Qz1f38 Qz20f7 Qz22ec Qz22eb Qz1f31 Qzd4 Qz3 Qz1d10 Qz1eef Qz1a9 Qz8b1 Qz1aad Qz12bc Qz1bef Qzf26 Qz1765 Qz248f Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2498 Qz2333 Qze3 Qz5 Qz1010 Qz1e Qz129f.
Import Qz22f1 Qz2479 Qz229a Qz227b Qz44f Qzd52 Qz18 Qzde Qz4f Qz2ac.
Import Qz1ebf Qz5d5 Qz247a Qz228a.
Import Qz2499 Qz6ac Qz8f2 Qz215b Qz1c32 Qz249a Qz249b Qz129a Qz184e Qz8b8 Qz1aac.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_row_head {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
exists prior old address lo items,Gd address items /\floored_rows s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.

Definition store_row_calls {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
let I:=fun x:state 64 F=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.

Theorem dispatch_store_rows input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_cache_head s bs pl rows n bo arr tx log builder msg fence first ->
store_row_head s bs pl rows n bo arr tx log builder msg fence first Gd ->
store_row_calls s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head (prior & old & address & lo & items & OK & Rows) Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At E Ev Warm Core Target Head)as(_ & key & ptr & addr & Fr & Name & Key & Fit & _ & P & C & Query).
rewrite Kb in Key;injection Key as <-;rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & w & _ & _ & Max & BT & TF & FM & MF & FH & Bs & Ts & _) & _) & _).
destruct Core as(bs0 & tx0 & B & T & _ & Reads).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & Gap & Before & After).
rewrite Journal in J;injection J as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & buf & Low & _ & BL & Buf & Room).
rewrite Bs in BL;injection BL as <-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite (f_equal (@globals _ _) E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as <-.
assert(Init:tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd)).
{ refine(conj(conj(read_indexes_state_frame s h bs tx E Reads) _) (conj (fun X R=>R) Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E
(storage_buffer_rows s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia) Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u L.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Hit)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 M) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite (f_equal (@globals _ _) E:globals h=globals s)).
pose proof(reached_return_time _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(setter_prefix h t ev bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) lower r site x args
(path_mapped _ _ _ _ M At) Name Fr Key ltac:(lia) Room Fit Order Gap After All
(Calls h At E kb cm target Key Ptr Cell) Init Run (N.le_trans _ _ _ Time Cut) Lex Here)as(Ready & Pass & Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(created_key_in_heap h bs tx msg fence first target New Bad).
Qed.
End Qz24ae.

Module Qz24af.
Import Qz247b.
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
Import Qzd65 Qz229a Qz182f Qz2131 Qz1f17 Qz1d0a Qzd4 Qz3 Qz1 Qzd52 Qz18 Qz249a Qz1659 Qz5 Qzc08 Qz159 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The warm storage table is selected by the message field. The key
   workspace may be below or above the header after table growth. *)
Theorem setter_warm_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
gas_cell s msg 160=Word(table_address r) ->truncate_row s hp r ->heap_ptr_at s hp ->
warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After ((Ix & prior & address & lo & items & OK & Rows) & Mode) Slot Tr H Q T K V Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(storage_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret
Tables Ix (or_intror Slot) M T K V Run).
+ exists prior,address,lo,items;split;[exact OK|].
exact(warm_query_rows s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret
M After Rows (or_intror Slot) Tr H Q T K V Run).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(warm_query_owned s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined
(or_intror Slot) Tr H Q T K V Run)).
Qed.
End Qz24af.

Module Qz24b0.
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
Import Qz215f Qz212c Qz2144 Qz212f Qz2130 Qz3e4 Qzde Qz1b3d Qz18 Qz247b Qz5 Qz6ac Qz54 Qz2ac.
Import Qz1 Qzd65 Qz1d0a Qz1f17 Qz2131 Qzd4 Qze97 Qzf0d Qzc08 Qzed2 Qz159 Qz6a5 Qzdf2 Qz1659 Qzebc Qz249a.
Import Qz1c13 Qz22ee Qzef6 Qzf0c Qz24af Qz1f0d Qzf18 Qzf21 Qz22ef Qz1531 Qz11ff Qz186f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_warm_call {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter c bs pl rows n bo arr tx log builder msg fence first kb target ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After (Rows & Mode) Run.
destruct(proj1(readable_storage_warm_trace c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run))
as(e & u & hp & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & E).
pose proof(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target c e
Low Fit Order Gap After G D B (or_intror(or_intror W)) Rows Mode)as Pre.
destruct(setter_warm_update e u bs pl rows n bo arr tx log builder msg fence first kb target b hp
(block_key_address bs) (n2w 1) rv Me After Pre Slot Tr H (or_intror Q) T K V Body)as(Ru & Qu).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target u t
Low Fit Order Gap After (f_equal (@globals _ _) E) (f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E) _ Ru Qu).
left;intros ptr _;rewrite (f_equal (@memory _ _) E:memory t=memory u);reflexivity.
Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem setter_warm_site {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
target site args body ls rt v:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb target ->
Qz81.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
tracked_setter z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here (Rows & Mode) En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
refine(setter_warm_call e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target
Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order
(cache_frame_eq x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low Fit Gap After _ Run).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target x e
Low Fit Order Gap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) Rows Mode).
Qed.
End Qz24b0.

Module Qz24b1.
Import Qz1981 Qz1377 Qzc08 Qz2302.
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
Import Qz133c Qz1f0d Qz1c13 Qz1f38 Qz20f7 Qz22ec Qz22eb Qz1f31 Qzd4 Qz3 Qz1d10 Qz1eef Qz1a9 Qz8b1 Qz1aad Qz12bc Qz1bef Qzf26 Qz1765 Qz248f Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2498 Qz2333 Qze3 Qz5 Qz1010 Qz1e Qz129f.
Import Qz22f1 Qz2479 Qz229a Qz227b Qz44f Qzd52 Qz18 Qzde Qz4f Qz2ac.
Import Qz1ebf Qz5d5 Qz247a Qz228a.
Import Qz2499 Qz6ac Qz8f2 Qz215b Qz1c32 Qz249a Qz249b Qz129a Qz184e Qz8b8 Qz1aac.
Import Qz249e.
Import Qz21de Qz22e7 Qz8c5.
Import Qz249f Qz21ab Qz1c09.
Open Scope N_scope.
Import Qz1 Qz24ac Qz1c11 Qz1f3a Qz11ff.
Import Qz24ad Qz212c Qz212d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import Qz24ae Qz24b0 Qz24a7 Qz24a0 Qz247b Qz105f.
(* This predicate only refers to the source of the dispatch. The
   directory may be re-read with a different heap or cache at the call. *)
Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=
fun _ items=>reserved_chain s bs tx msg fence first frames ->
forall p r,List.In(p,r)frames ->forall base len,relocated_segment s p base len ->
forall q,List.In q items ->apart_from(watched_region base len)q.

Definition store_source {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
store_cache_head s bs pl rows n bo arr tx log builder msg fence first /\
exists ws item old,live_cache s ws item /\
separated_setter_rows s bs pl rows n bo arr tx log builder msg fence first old item Gd.

Import Qz2336.
Definition storage_read_steps {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
let I:=fun x:state 64 F=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\
(f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h original_phrase u ->
cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch).

Theorem store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->caller_table_links s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
store_source s bs pl rows n bo arr tx log builder msg fence first Gd ->
storage_read_steps s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev (child & rec & a & b & Fr & Lo & Gap & Stack & L) Core LinksAt Target U P Cut M Journal (Head & cw & item & old & Live & Log & floor & address & lo & items & OK & Rows & Apart)
h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold active_child in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & KeyGap & Before & After).
rewrite Journal in J;injection J as <-.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & key & Low & _ & BL & Key & Fit).
rewrite Bs in BL;injection BL as <-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite <-(f_equal (@globals _ _) E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as <-.
change(2701131776<=w2n kb)in Low.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u Visit.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Hit)as(b0 & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 M) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(setter_warm_site h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (h,target,Gd) site args body ls rt v
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order _
(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)
KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item (proj1 Cache) Live)as(-> & ->).
assert(Initial:separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(rows_frame_step s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E
(storage_buffer_rows s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia) Rows)). }
pose proof(rows_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All
(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache) Before KeyGap After Initial)as Reads.
destruct Core as(bs0 & tx0 & B & T & Code & Read).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:lookup_indexes s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm0 & target0 & Ptr0 & Cell0 & Safe & Readable).
assert(Mem:memory h=memory s)by exact(f_equal (@memory _ _) E).
unfold gas_cell in Ptr0,Cell0;rewrite <-Mem in Ptr0,Cell0.
unfold gas_cell in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as <-;rewrite Cell in Cell0;injection Cell0 as <-.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_ & Linked & _).
assert(HeadLinks:remaining_links h tx).
{ apply(proj2(call_records_frame s h tx msg E)).
unfold remaining_links;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h original_phrase u ->
Qz81.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->
separated_setter_rows (set_locals ol(dec_clock u)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:calls_here original_phrase(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u original_phrase read_args ol Visit Here). }
destruct(current_cache_from_original input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc
(path_mapped _ _ _ _ M At) HeadLinks Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Safe Ptr Cell
(readable_block_frame s h bs target E Readable) ChCache (cache_placed_eq s h ws bs E Placed) PW Sep Lex Call En)
as(-> & Addr & Links & Transfer & Place & fresh & Prefix & Gaps & Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Call En)as Enter.
pose proof(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) x (set_locals ls(dec_clock x))
ltac:(lia) Fit Order KeyGap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(setter_current input ctxt s0 k lower s (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws fresh v
D Site (Qze3.reached_trans _ _ _ _ _ _ At Enter) U P Work WS Before After Prefix Place Gaps Order
(setter_readable _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init) Addr Init
Clear ltac:(lia) Fit KeyGap ltac:(lia) (All site x Lex) Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Safe Ptr Cell
(readable_block_frame s h bs target E Readable) ChCache (cache_placed_eq s h ws bs E Placed) PW Lex Call En)
as(-> & Pc & C & K & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Call En)as Enter.
refine(setter_original input ctxt s0 k lower s (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache v
D Site (Qze3.reached_trans _ _ _ _ _ _ At Enter) U P Work WS Before After C Pc Loc Order K Addr _
Required Run Cut).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) x (set_locals ls(dec_clock x))
ltac:(lia) Fit Order KeyGap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.

Theorem store_driver_from_source input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->caller_table_links s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_source s bs pl rows n bo arr tx log builder msg fence first Gd ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head & ws & item & old & _ & _ & prior & address & lo & items & OK & Rows & _).
refine(dispatch_store_rows input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))
_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time) Pre).
Qed.
End Qz24b1.

Module Qz24b2.
Import Qz247b.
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
Import Qz1c09 Qz1f38 Qz2011 Qz8b7 Qzd4 Qz1c08 Qz1850 Qz184e Qz54 Qzed2 Qz22f1 Qz247c Qz2478 Qz248e Qz24b1 Qz1981 Qz1377 Qze96 Qze97 Qz670 Qzc08 Qzc0d.
Open Scope N_scope.
Import ListNotations.

(* A single row list witnesses both storage access and journal replay. *)
Lemma rows_protect_journal {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall r,List.In r inner ->forall c k,instance_segments r c k ->segment_apart b len c k) ->
journal_separated x tx log b len.
Proof.
intros(prior & (count & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv) & _) Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & A).
destruct(Ext hp old fresh warm Lay)as(Group & _).
destruct(proj1 Group q (in_or_app _ _ _ (or_introl I)))as(Rq & _).
assert(q=r)by exact(reusable_address_unique x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.

Lemma rows_parked {F}(x:state 64 F) frames bs pl rows n bo arr tx log buf address msg fence first lo inner:
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner ->
(forall r,List.In r inner ->apart_from
(fun b len=>exists p q,List.In(p,q)frames /\relocated_segment x p b len)r) ->
parked_journal x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior & (count & H) & _).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(rows_protect_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.

(* Before cache growth no inner table can intersect a cache segment.
   The same argument applies to old segments after partial relocation. *)
Theorem store_from_low_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner (Gd:row_guard):
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
w2n bs<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->
Gd address inner ->store_source s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Rt & _ & Ext & _) & _).
pose proof(receipt_cache_initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Cap & BT & TF & FM & MF & FH & _).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item W ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- pose proof(cache_regions_fit s bs ws item Low W)as Fit.
split.
+ intros b len Seg;right;exact(N.le_trans _ _ _ (proj2(proj2(Fit b len(or_intror Seg)))) Gap).
+ exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group & _).
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r c k
Group (in_or_app _ _ _ (or_introl I)) S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.

Lemma load_from_low_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first frames ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap s frames.
Proof.
intros W Low Place Rt (owns & _ & Above).
split;[exact(receipt_cache_initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(cache_regions_fit s bs ws item Low W)as Fit.
destruct Rt as(hp0 & os & fs & ws0 & _ & _ & _ & BT & TF & FM & _).
destruct W as(K & (_ & Sl) & _ & _ & B & V & Str & T).
intros hp w q C.
destruct(cache_transfer (state_frame s) s hp w q eq_refl eq_refl eq_refl C)as(K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as <-.
assert(E:q=item).
{ refine(reusable_address_unique s hp bs q item
(conj B'(conj V'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(fresh_contents_reusable _ _ _ _ _ _ T)))) _).
change(gas_cell s ws 32=panSem.Word(table_address q))in Sl';congruence. }
subst q;intros b len c k (p & r & I & Rel) Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End Qz24b2.

Module Qz24b3.
(* Definitions only. Low-level imports, so that the module defining payment_seed can import this one. *)
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz81 Qz54 Qz1 Qzf Qz1b4 Qz1b3 Qz3b8 Qz3c3 Qzd4 Qzde Qz8b7 Qz8b1 Qz325 Qz467 Qzf4a Qzf50 Qzf0c Qzf51 Qz22e7 Qz1e6f Qz167d Qz1da Qzf46.

Open Scope N_scope.

(* Everything one replay needs, at a single state. *)
Definition live_replay_data {F}(s:state 64 F)child:=exists bs pl rows n bo arr tx log buf address msg fence first floor,
caller_table_links s /\creation_journal_bounds bs tx log bo arr floor /\
rollback_live s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first /\
frame_record child /\child_message_links s child msg.
(* A replay is needed at this head: the epilogue restores, or the child failed and a creation finish may restore again. *)
Definition replay_head {F}(s:state 64 F)child:=~unchanged_epilogue_entry s \/gas_cell s child 160<>panSem.Word(n2w 0).

(* What the consumers use of one creation finish: the child's rows, the words from the continuation record up outside the
   child's own record, and the child's credit. *)
Definition creation_kept {F}(ready mid:state 64 F)(rec child:word 64):Prop:=
nested_child_rows mid child /\
(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory ready a) /\
spendable mid child<=spendable ready child.
Definition clean_creation_effects {F}(start:state 64 F)(cut:N):Prop:=
forall fin ready mid child rec,reached Qz1e.entry_call start Qz325.finish_body fin ->active_child fin child ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz325.finish_body fin creation_finish_prefix ready ->state_frame ready=state_frame fin ->
has_word ready(strlit "child")child ->has_word ready(strlit "kind")(n2w 2) ->gas_cell ready child 160=panSem.Word(n2w 0) ->
nested_child_rows ready child ->evaluate(creation_finish_prefix,ready)=(None,mid) ->cut<=clock mid ->creation_kept ready mid rec child.

(* The weakest form the consumers use. Clause 2 speaks about one state, the finishing driver head. Clause 3 is the effect of
   one finish of a creation child that did not fail. *)
Definition rollback_heads_from {F}(start:state 64 F)(cut:N):Prop:=
(forall head pre child,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->active_child(dec_clock pre)child ->nested_child_rows(dec_clock pre)child) /\
(forall head pre site fin child,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->follows_route finish_edges frame_iteration(dec_clock pre)finish_invocation site ->state_frame fin=state_frame site ->
reached Qz1e.entry_call start Qz325.finish_body fin ->active_child(dec_clock pre)child ->
replay_head(dec_clock pre)child ->live_replay_data(dec_clock pre)child) /\
clean_creation_effects start cut.
End Qz24b3.

Module Qz24b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz246a Qz2302 Qzc0d Qz1857 Qz1f31 Qz184 Qz670 Qzc08.
Open Scope N_scope.

Lemma cache_gap_of_instance {F}(s:state 64 F) msg hp ws item:
witness_storage_cache s hp ws item ->w2n ws<=w2n msg ->
apart_from(recipient_region msg)item ->recipient_cache_gap s msg.
Proof.
intros(W & (_ & Slot) & _ & _ & R) Low Apart top w i (W1 & (_ & Slot1) & _ & _ & R1).
rewrite W in W1;injection W1 as <-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite <-(read_ready_instance s top i R1),<-Addr,(read_ready_instance s hp item R).
exact(conj Low Apart).
Qed.
End Qz24b4.

Module Qz24b5.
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
Import Qz1f0d Qz1d10 Qz21e5 Qz1a9 Qzf21 Qz54 Qz81 Qz246a Qz24b4 Qz22f1 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
load_cache_head start s ev rec /\recipient_cache_gap (state_frame s)msg.
Proof.
intros D start Site Links Owner.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Kb & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)
as(_ & ws & item & WS & Work & _ & Loc & _ & Prefix & Apart).
pose proof(cache_frame_eq s (state_frame s) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold Qz138d.evm_key_name in Kb;rewrite Kb in Eq;injection Eq as <-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp & _ & _ & _ & _ & Cache) & _).
pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply(cache_gap_of_instance (state_frame s) msg hp ws item Cache ltac:(lia)).
intros c len d size (-> & ->) Seg;exact(proj2(proj2(Loc d size Seg))).
Qed.
End Qz24b5.

Module Qz24b6.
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

Import Qz1af8 Qz1f51 Qz1f52 Qz1bf8 Qz1bf7 Qz20a6 Qzd4 Qz3 Qz1 Qz189e Qz1899 Qz189f Qzfb0 Qz1a9 Qz4a Qzde Qz8b1 Qz127b Qz473 Qz477 Qz1b35 Qz1b38 Qz1b28 Qz18 Qz1374 Qz2c Qz20a7 Qz81 Qz479 Qz54 Qz55 Qz3ab Qz165f Qze3 Qz5 Qz1e Qz3c3 Qz12c1 Qz63.
Import Qzd7b Qz6f5 Qz1c2b Qz1bef Qz12d4 Qz20ab Qz188a BBCopy.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate dispatcher.

Theorem light_log_dispatch {F}(start a out:state 64 F) ev rec l op:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs (state_frame a) ev rec l ->placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(copy_cells a ev Bf Ba (Ready ev (proj1(proj1 St))))as(H32 & G64 & Gas & Align & _).
assert(Al:len_aligned a ev)by(eexists;exact(conj H32 Align)).
set(gas:=load_table(memory a)ev 64)in *.
set(height:=load_table(memory a)ev 16).
assert(H16:gas_cell a ev 16=Word height)by apply load_cell_word.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y)by(intros;apply(qbb_frame a x y ev rec);assumption).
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
pose proof(executing_stack_data a en ev rec MG St)as Sen.
assert(W:watched_logs en ev rec l)by(change(watched_logs (state_frame en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(log_meter_body start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz & _) & Bz & _ & Oz & _).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(frame_call_banked a out ev rec _ Fetch M Fe Gap (fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(buffered_handler_frame_call a out ev rec _ Fetch M Fe Gap (conj(proj1 St)Bf) _ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz & _) & Bz);exact(conj(proj1 Sz)Bz).
Qed.
End Qz24b6.

Module Qz24b7.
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

Import Qz1af8 Qz1f51 Qz1f52 Qz1bf8 Qz1bf7 Qz20a6 Qzd4 Qz3 Qz1 Qz189e Qz1899 Qz189f Qzfb0 Qz1a9 Qz4a Qzde Qz8b1 Qz127b Qz473 Qz477 Qz1b35 Qz1b38 Qz1b28 Qz18 Qz1374 Qz2c Qz20a7 Qz81 Qz479 Qz54 Qz55 Qz3ab Qz165f Qze3 Qz5 Qz1e Qz3c3 Qz12c1 Qz63.
Import Qz20a9 Qz20aa Qz20ab Qz159 Qz4f.
Import Qz20ac Qz18c6 Qze93 Qz2ee Qz3c9 Qze63 Qz10 Qzc Qz188a.
Import Qzf0d Qz20a8 Qzd7b Qz6f5 Qz20ae BBCopy Qz24b6.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem watched_log_footprint {F}(start a out:state 64 F) ev rec l op (hp:word 64) (Q:word 64->Prop):
frame_log_storage a ev l hp Q ->
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_footprint a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(copy_cells a ev Bf Ba (Ready ev (proj1(proj1 St))))as(H32 & G64 & Gas & AlignLen & _).
assert(Al:len_aligned a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=load_table(memory a)ev 64)in *.
set(height:=load_table(memory a)ev 16).
assert(H16:gas_cell a ev 16=Word height)by apply load_cell_word.

pose proof Storage as(data & count & cap & H & Hi & _ & _ & _ & _ & _ & _ & Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>log_footprint a (state_frame z) ev rec hp Q).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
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
pose proof(executing_stack_data a en ev rec MG St)as Sen.
assert(W:watched_logs en ev rec l)by(change(watched_logs (state_frame en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite G;exact H).
pose proof(log_guard_body start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|]. change(frame_log_storage(state_frame en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz & _) & _ & Arena & _) & B & T & Keep & Slots & stop & Le & _ & _ & _ & _ & Hs & Lim & _).
destruct Arena as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Align & _).
unfold heap_ptr_at in Hs;rewrite Hh in Hs;injection Hs as <-.
rewrite G in B,T;rewrite Mem in Keep;unfold gas_cell in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Mz:mapped z)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(caught_handler_body u out exn(proj1 Mz)Er Handler)as(err & ls & v & rv & -> & Arg & Body & End).
set(entry:=set_locals ls(dec_clock u))in *.
assert(Pre:log_footprint a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev & Cur & Empty & _) & B & T & Keep & Slots & stop & Hs & Align & Bounds).
destruct(exception_frame_keys entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys & Words).
pose proof(executing_stack_floor a ev rec St)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal (@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal (@globals 64 F)End).
split;[exact(proj1(proj1(proj1(light_log_dispatch start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+ intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+ split.
* intros i I;rewrite<-(Slots i I);unfold gas_cell;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
* exists stop;split;[unfold heap_ptr_at;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.

(* A scratch log vector is already above the message. For a grown vector
   only the lower edge of the allocation matters to these two reads. *)
Definition log_target_floor {F}(a:state 64 F) ev (msg:word 64):=
forall l data,gas_cell a ev 88=panSem.Word l ->gas_cell a l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+40<=w2n data.

Lemma log_target_cells {F}(start a out:state 64 F) ev rec l op bs tx msg fence first owns:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
runtime_tables_owning a bs tx msg fence first owns ->
gas_cell out ev 112=gas_cell a ev 112 /\
(log_target_floor a ev msg ->gas_cell out msg 32=gas_cell a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call
(hp & old & fresh & warm & H & _ & Max & _ & _ & _ & Size & Room & _).
change(w2n heap_limit)with scratchStart in Max.
assert(Storage:frame_log_storage a ev l hp (fun c=>log_target_floor a ev msg /\c=(msg+n2w 32)%w)).
{ change(watched_logs a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n & cap & Slot & Vec & Low & High & Pos & Fit & End & _) & _ & Ptr).
rewrite Ptr in Slot;injection Slot as <-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c (Floor & ->);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr (proj1 Vec) Heap);lia. }
destruct(watched_log_footprint start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)
as(_ & _ & _ & Keep & Slots & _).
exact(conj (Slots 112 (or_introl eq_refl))(fun Floor=>Keep _ (conj Floor eq_refl))).
Qed.
End Qz24b7.

Module Qz24b8.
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
Import Qz1f51 Qzd4 Qz1376 Qz1f4a Qz2487 Qz24b7 Qz1377 Qz54.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma packet_log_target {F}(x s:state 64 F) ev msg rec l:
memory s=memory x ->receipt_packet_floor x ev msg ->watched_logs (state_frame s) ev rec l ->
log_target_floor s ev msg.
Proof.
intros E Floor (( _ & Log) & _) p d Slot Ptr Low.
pose proof(packet_floor_log x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.

Lemma packet_destruct_bounds {F}(x s:state 64 F) ev msg rec:
memory s=memory x ->receipt_packet_floor x ev msg ->full_packet s ev rec ->
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,relocated_segment s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor (tab & keys & nodes & ord & cap & size & stride & _ & _ & _ & Owned & _).
split;[exact(packet_floor_log x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold relocated_segment,gas_cell in R;now rewrite E in R.
Qed.
End Qz24b8.

Module Qz24b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20c4 Qz2009 Qz1b25 Qz450 Qz3c9 Qz189e Qz1899 Qz188a Qz1a9 Qzde Qz8b1 Qz127b Qz1aff Qz200b Qz1be4 Qz2065 Qz18 Qz200a Qz1bbe Qz1bb2 Qz1b0f Qz1b11 Qz1b1b Qz4b7 Qz2007 Qz1b1e Qz81 Qz5 Qz1e Qz1895 Qz1bb6 Qz1b1c Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma packet_memory_bank input ctxt s0 k a u v ev rec:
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

Lemma packet_memory_writes input ctxt s0 k a u v ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
placeP a ev rec l ->
placeP u ev rec l /\
forall x,kept_class ev rec x ->handler_outside ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- split;[exact(keccak_dispatch_place input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(keccak_dispatch_cell input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ split;[exact(copy_dispatch_place input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(copy_dispatch_cell input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(copy_dispatch_place input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(copy_dispatch_cell input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(rdc_dispatch_place input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(rdc_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+ split;[exact(mcopy_dispatch_place input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(mcopy_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(mload_dispatch_place a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(mload_dispatch_cell a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(output_dispatch_place input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(output_dispatch_cell input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ split;[exact(wide_store_dispatch_place a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(wide_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+ split;[exact(byte_store_dispatch_place a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(byte_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End Qz24b9.

Module Qz24ba.
Import Qz2489.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qz1867 Qz1ab1 Qz1c5e Qz1af5 Qz1af8 Qz22c6 Qz2233 Qz2090 Qz1b10 Qz1b08 Qz17c Qz3c9 Qz1893 Qz1899 Qz189f Qz1a9 Qz4a Qz1376 Qz3d1 Qz23 Qz6ad Qz152b Qz152c Qz1aac Qz1aad Qz1aff Qz18 Qz1374 Qz2c Qz136c Qz188c Qz136f Qz81 Qz248b Qz2488 Qz1377 Qzf0d Qz5 Qz670 Qz1e Qz1895 Qz8f2 Qz6ac Qzc49 Qz159 Qz1b70 Qz1b71 Qz4f.
Import Qz1b11 Qz1b0f Qz127b Qz63.
Import Qz24b9 Qz20c4 Qz44f Qz1b1e Qz4b7 Qz450 Qz2065.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst dispatcher.

(* Memory operations, arithmetic, BLOCKHASH and TLOAD each preserve the words above the root message.
   Share the proof that this covers all relocated packet arrays. *)
Theorem packet_arithmetic_keeps input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (byte:word 8) bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
(read_memory_code a (w2n byte) ->placed_frame_buffer a ev) ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
current_chain a ev rec tail ->runtime_tables_owning a bs tx msg fence first owns ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->ordered_segments a PropertyOfSegment ->
(forall x,owned_packet_cell a ev x ->memory out x=memory a x) /\
xinv ev rec tail l out /\ observed_equal a out ev rec /\ ordered_segments out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_ & Ps & _).
pose proof Live as(Sx & (Act & Tl & _) & Pl & L88).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
change(w2n heap_limit)with scratchStart in Hi.

assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Obs:observed_equal a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(packet_memory_bank input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx (Buf LoadOp) Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:priced_arithmetic_byte(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(log_arith_checks byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(tload_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l /\
FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\
(forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\
(forall x,kept_class ev rec x ->handler_outside ev rec x ->scratchStart<=w2n x ->
w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(packet_memory_writes input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx (Buf LoadOp) Fe Gap (conj Sx(conj Pl L88)))as(Placed & Protect).
pose proof(keccak_ready_at_dispatch start a Ms (declaration_base guestAst _ s0 D) Site)as Rdy.
destruct(memory_read_interval input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx (Buf LoadOp) Fetch Fe Low Gap Hp Hi Call)as(_ & Keys & Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(block_key_address bs)+52<=scratchStart)by lia.
split;[exact(tload_dispatch_place input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(tload_hole_dispatch input ctxt s0 k a out ev rec kb(block_key_address bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia) ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(tload_dispatch_cell input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(log_arith_checks byte Ar))as Check.
split;[exact(arith_dispatch_place2 input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(arith_interval_dispatch2 input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(arith_dispatch_cell2 input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia) Cell Call).
- assert(Check:ancestor_dispatch_check(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(anc_dispatch_place start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(anc_interval_dispatch start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(anc_dispatch_cell start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia) Cell Call). }
destruct Effects as((Wo & Plo & L88o) & Heap & Wint & High).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
(* relocated heap words lie above the workspace *)
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n msg+176<=w2n x /\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len (or_introl Rs))as Mb.
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
assert(Keep:forall x,owned_packet_cell a ev x ->memory out x=memory a x).
{ intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A Hlow)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2). }
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa (proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra)) Out (conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(ordered_steady a out ev rec tail root stack PropertyOfSegment Chain N Tl Old (proj1 Wo) Obs
(ample_headers a out ev rec (proj1 Chain) (proj1(proj1 Wo)) Fe Act (fun x A _=>Keep x A)) _).
intros b0 len0 Alloc.
refine(packet_headers_preserved a out ev rec Fe Act (fun a A _=>Keep a A) b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Theorem packet_arithmetic input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (byte:word 8) bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
current_chain a ev rec tail ->runtime_tables_owning a bs tx msg fence first owns ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->ordered_segments a PropertyOfSegment ->
xinv ev rec tail l out /\ observed_equal a out ev rec /\ ordered_segments out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(packet_arithmetic_keeps input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment
D Site Cases Front (fun _=>Buf) Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End Qz24ba.

Module Qz24bb.
Import Qz2489.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qz1c5e Qz21bc Qz20c4 Qz450 Qz1899 Qz188a Qz44f Qz1a9 Qzde Qz127b Qz23 Qz2065 Qz18 Qz15af Qz81 Qzf0d Qzdde Qz5 Qze3 Qz1e Qz159 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The priced and memory cases share one table frame. The latter can
   touch the sponge workspace, so use only the interval starting at bs. *)
Lemma packet_read_regions input ctxt s0 k a out ev rec (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
(priced_stack_at a op \/read_memory_code a (w2n op)) ->
w2n sponge_frontier<=w2n bs ->placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
runtime_tables_owning a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(frame_dispatch_call,a)=(None,out) ->preserves_regions a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
pose proof(executing_stack_floor a ev rec X)as Low.
assert(Effect:(forall key,List.In key table_global_keys ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\
forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Low Gap (proj1 X) Hp Max Run)
as(_ & Keys & Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(memory_read_interval input ctxt s0 k a out (w2n op) ev rec hp D Site Mem
(keccak_ready_at_dispatch start a Ms (declaration_base guestAst _ s0 D) Site)
M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_ & Keys & Write).
split;[exact Keys|intros p L End;exact(Write p (N.le_trans _ _ _ Front L) End)]. }
destruct Effect as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(arith_runtime2 a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix (N.le_refl _) _ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exact Keep.
Qed.

Import Qz2090 Qz3d1 Qz1374 Qz248b Qz248c Qz24ba Qz2488 Qz189f.

Lemma packet_nonwriter_owner input ctxt s0 k a out root stack ev rec tail l (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
((read_arithmetic op \/w2n op=64 \/w2n op=92) \/priced_stack_at a op \/read_memory_code a (w2n op)) ->
w2n sponge_frontier<=w2n bs ->placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->current_chain a ev rec tail ->
runtime_tables_owning a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->
packet_owner a bs tx msg fence first ->receipt_order a ->
((read_arithmetic op \/w2n op=64 \/w2n op=92) ->preserves_regions a out bs tx msg fence first) ->
packet_owner out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(packet_owner_move a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
exact(packet_read_regions input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other
Front Buf Arena Fetch M Fe Gap (proj1 X) Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+ refine(proj1(proj2(proj2(packet_arithmetic input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site _ Front Buf Arena Fetch M N X C Rt Run Old (conj Prev Order)))));tauto.
+ pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
exact(proj1(proj2(proj2(packet_priced input ctxt s0 k a out root stack ev rec tail op hp l Q
D Site Price Fetch M N X Hp Max C Run (conj Prev Order))))).
+ exact(proj1(proj2(proj2(packet_arithmetic input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site (or_intror Mem) Front Buf Arena Fetch M N X C Rt Run Old (conj Prev Order))))).
Qed.
End Qz24bb.

Module Qz24bc.
Import Qzd4.
Import Qz2489.
Import Qz46f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3e Qz1959 Qz2090 Qz182f Qz450 Qz1893 Qz1898 Qz188f Qz189f Qz1f4a Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz1b65 Qz1b67 Qz5d5 Qz5f7 Qz10 Qz1b66 Qz15af Qz1ff6 Qz1fe6 Qz1ecd Qz18b3 Qz1afa Qz81 Qz54 Qz55 Qz234d Qz24ba Qz248b Qz2487 Qz2488 Qze3 Qzf0d Qz5 Qz1fc7 Qz1e Qzc Qz3b9 Qz1958.
Import Qz1f4d Qz127b.
Import Qz20c4 Qz44f.
Import Qz208f BBCopy Qz1bb6.
Import Qz248c Qz24bb Qz21bc.
Import Qz1af9 BBPc Qz46f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_segments_frame (s t:S) Q:
state_frame t=state_frame s ->packet_segments s Q ->packet_segments t Q.
Proof.
intros Frame Old ev rec tail (E & R & Ch) p r I b len Item.
rewrite(f_equal (@globals 64 _) Frame:globals t=globals s)in E,R.
pose proof(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Frame)) Ch)as Chain.
apply(Old ev rec tail (conj E(conj R Chain)) p r I b len).
change(packet_allocations (state_frame s) p b len);rewrite <-Frame;exact Item.
Qed.

Lemma packet_stack_frame (s t:S) msg:
state_frame t=state_frame s ->receipt_packet_stack s msg ->receipt_packet_stack t msg.
Proof. exact(packet_segments_frame s t (above_message msg)). Qed.

Lemma packet_owner_frame (s t:S) bs tx msg fence first:
state_frame t=state_frame s ->packet_owner s bs tx msg fence first ->packet_owner t bs tx msg fence first.
Proof.
intros Same (owns & R & All);exists owns.
exact(conj(preserve_reservations_frame s t bs tx msg fence first Same owns R)
(packet_segments_frame s t owns Same All)).
Qed.

Definition packet_read_step (start:S) bs tx msg fence first (Live:S->Prop):=
forall x a u (op:word 8),Live x ->(read_arithmetic op \/w2n op=64 \/w2n op=92) ->
state_frame a=state_frame x ->reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first.

Theorem packet_unchanged_chain {F}(start s t:state 64 F) ev rec tail l:
packet_full_head start s ->current_chain s ev rec tail ->clock t<=clock s ->
observed_equal s t ev rec ->xinv ev rec tail l t ->
packet_full_head start t.
Proof.
intros(B & X) Cs Time Obs Xt.
pose proof B as(ev0 & rec0 & tail0 & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof Cs as(E & R & C).
destruct(proj1 Live)as(V & Cur & _);unfold active_child in V;rewrite E in V;injection V as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_ & Pk).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp & La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(parked_banks_observed s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0 & Xs) & _).
pose proof Xs as(_ &(_ & Tl & _) & _).
pose proof(parked_packets_frame s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St & _).
pose proof(proj1 St)as(Et & Crt & _).
assert(Ct':current_chain t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' & R' & C').
unfold active_child in Et;rewrite Et in E';injection E' as <-;rewrite Crt in R';injection R' as <-.
pose proof(chain_determined t ev rec _ Sp _ C')as Eq2;injection Eq2 as <-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.

Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F) bs tx msg fence first x:=
Live x /\packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x.

Lemma packet_history_forget {F}(Live:state 64 F->Prop) start bs tx msg fence first head x:
live_history (packet_live Live start bs tx msg fence first) head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run (proj1 La) (fun On'=>proj1(Lb On'))).
Qed.

Definition receipt_packet_ranges {F}(head:state 64 F) lower (Live:state 64 F->Prop):=
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
List.In(w2n op)packet_ranges ->copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true.

Lemma packet_remaining_byte {F}(a:state 64 F)(op:word 8):
~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
~priced_stack_at a op ->
(List.In(w2n op)packet_ranges ->copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true) ->
List.In(w2n op)packet_writers.
Proof.
intros Ex P Ranges.
assert(N:~read_arithmetic op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~read_memory_code a (w2n op))by(intro H;apply Ex;now right).
destruct(pending_read_byte a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C & St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold packet_ranges in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Definition receipt_packet_steps {F}(start head:state 64 F) lower bs tx msg fence first (Live Aux:state 64 F->Prop):=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Aux x ->banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(cleanup_step(dec_clock x)y j ->gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
reached driver head frame_dispatch_call a ->lower<=clock u ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y).
End Qz24bc.

Module Qz24bd.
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
Import Qz1866 Qz1867 Qz1372 Qzd4 Qz3 Qz1 Qz6c0 Qz1273 Qz4a Qz1376 Qz18 Qz1374 Qz188c Qz6f5 Qz1981 Qz1377 Qz1375 Qz4f.
Open Scope N_scope.

Theorem active_deletion_packet {F}(entry finish:state 64 F)root stack ev rec tail bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped entry ->
packet_state entry ev rec tail ->reserved_chain entry bs tx msg fence first((ev,rec)::tail) ->
has_word entry(strlit "t")(load_table(memory entry)ev 136) ->
has_word entry(strlit "key")key ->FLOOKUP(locals entry)(strlit "value")=Some(Val val) ->
evaluate(function_body guestFn_htab_set,entry)=(Some(panSem.Return v),finish) ->
reserved_chain finish bs tx msg fence first((ev,rec)::tail) /\packet_state finish ev rec tail.
Proof.
intros N Me (Pk & Tf' & Sep) Cq Tl K V Set_.
pose proof Pk as(tab & keys & nodes & ord & cap & size & stride & Q136 & Re & Order & _).
pose proof(sep_instance entry ev tail tab keys nodes ord cap size stride Sep Q136 Re)as Sp'.
assert(T:has_word entry(strlit "t")tab).
{ unfold load_table in Tl;change(memory entry(ev+n2w 136)%w)with(gas_cell entry ev 136)in Tl;rewrite Q136 in Tl;exact Tl. }
destruct(ready_heap entry tab keys nodes ord cap size stride Re)as(hp & Hp & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(deletion_step_keep entry finish tab keys nodes ord key x cap size stride val v Re Me T K V Set_);
[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;repeat split;right;lia]. }
split;[|split;[|split]].
- destruct Cq as(owns & Rt & Res).
destruct(active_set_reserve entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key val v Rt Fe Q136 Re Order
(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' & Act).
eexists;split;[exact Rt'|].
intros q r'[E|I] b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(nested_records_above _ _ _ _ _ N q r' I)as(Above & Fq).
pose proof(full_pair entry q r'(Tf' q r' I))as(tq & ok & on & oo & oc & sz & st & Pq & _ & Oq & _ & Rq104 & _).
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fq as(_ & Rq & _);change scratchEnd with 2965299200 in Rq.
assert(Rs:relocated_segment entry q b len).
{ apply(relocated_back_five entry finish q tq b len Pq).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I2;apply Keep;rewrite frame_slot_offset by(cbn in I2;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O & A);split;[left;exact O|exact A].
- exact(full_table_set entry finish ev rec key val v Pk Me Fe Tl K V Set_).
- exact(active_set_keeps_tail entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v hp N Tf' Hp Re Order Me T K V Sp' Set_).
- intros addr st A S H.
unfold gas_cell in A;rewrite Keep in A by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold gas_cell in Q136;rewrite Q136 in A;injection A as <-.
destruct(deletion_step entry finish tab keys nodes ord key cap size stride val v Re Me T K V Set_)as(Rf & _).
destruct(ready_stride finish tab keys nodes ord cap size stride Rf)as(S8 & Sb).
rewrite S8 in S;injection S as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
subst st.
exact(active_set_keeps_sep entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v N Tf' Re Order Me T K V Sp' Set_).
Qed.
End Qz24bd.

Module Qz24be.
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
Import SourceSemantics Parameters.
Import Qz24bd Qzd4 Qz3 Qz1 Qz6c0 Qz1273 Qz1881 Qz188a Qz4a Qz2c2 Qzde Qz8b1 Qz1b51 Qz1f22 Qz18 Qz1374 Qz2c Qz6f5 Qz5 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
(* executing_stack_state across a step that keeps every global but heap_ptr and every cell from rec up. *)
Lemma executing_stack_outer_keys {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->(w2n addr+8<=w2n rec+104 \/w2n ev<=w2n addr) ->memory t addr=memory s addr) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros (Lo & Roof & _) Gap Gk Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
Theorem deletion_rj {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped s ->
rj_inv o ev rec tail l bs tx msg fence first s ->
has_word s(strlit "t")(load_table(memory s)ev 136) ->
has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val val) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return v),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N M ((Ex & Pk & Place & L) & C & Obs) Tl K V Run.
destruct(active_deletion_packet s t root stack ev rec tail bs tx msg fence first key val v N M Pk C Tl K V Run)as(Ct & Pt).
pose proof(proj1 Pk)as(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & Rec & _).
assert(T:has_word s(strlit "t")tab).
{ unfold load_table in Tl;change(memory s(ev+n2w 136)%w)with(gas_cell s ev 136)in Tl;rewrite Pub in Tl;exact Tl. }
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.

assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Ex))as(ev' & rec' & A & B & _ & H & _).
pose proof(proj1(proj2(proj1 Ex)))as Cur;rewrite Cur in B;injection B as <-;exact H. }
assert(Keep:forall p,w2n rec<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory s p).
{ intros p High Band;apply(deletion_step_keep s t tab ok on oo key p oc size stride val v R M T K V Run).
- change(w2n heap_limit)with scratchStart;lia.
- destruct Order as(Floor & O & N1 & Kt & Tab);unfold table_apart,seg_apart;lia. }
assert(Hi:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split;[exact Ct|]].
- split;[exact(executing_stack_outer_keys s t ev rec Fr Gap (htab_set_frame_keys s t _ (proj1 M) Run) Keep Ex)|].
split;[exact Pt|split;[intros base cap;rewrite !Hi by lia;exact(Place base cap)|now rewrite Hi by lia]].
- intros p H;rewrite <-(Obs p H);apply Keep.
all: destruct H as([(i & Small & ->)|Above] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|lia].
Qed.
End Qz24be.

Module Qz24bf.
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
Import Qz224d Qz24be Qz2212 Qz101e Qzd4 Qz3 Qz3e4 Qz8b1 Qz1b51 Qz1b3d Qz18 Qz649 Qz1374 Qz2ac Qz3d2 Qz31e Qz81 Qz6f5 Qz5 Qz1010 Qz149 Qzd3 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_site_rj {F}(o h x t:state 64 F)root stack ev rec tail l bs tx msg fence first site args body ls rt ret:
mapped h ->active_child h ev ->nested_frames root stack ((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M Ev N J At Here (vs & Args & Look & Tick) Run.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2(proj1 J))))as(tab & ok & on & oo & oc & size & stride & Slot & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101e.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
refine(deletion_rj y t o root stack ev rec tail l bs tx msg fence first key (Word val) ret N Mu
(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N eq_refl eq_refl eq_refl J) _ K V Run).
unfold load_table;change(memory y(ev+n2w 136)%w)with(gas_cell x ev 136);rewrite Slot;exact T.
Qed.
End Qz24bf.

Module Qz24c0.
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

Import Qz12d4 Qz3 Qz1 Qz1c1f Qz2ee Qz1a9 Qz127b Qz473 Qz1c18 Qz1b51 Qz18 Qz1374 Qz2c Qz10 Qz81 Qz54 Qz165f Qz5 Qz1c5c Qz1c5d Qzc.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma destruct_chain_dispatch {F} main(start a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->
(forall h y r,reached main start (function_body(simple2_decl 255))h ->
state_frame h=state_frame a ->evaluate(function_body(simple2_decl 255),h)=(r,y) ->finish_or_error r ->
rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->
rj_inv a ev rec tail l bs tx msg fence first out /\placed_frame_buffer out ev.
Proof.
intros Site Fetch M N Body Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z /\placed_frame_buffer z ev).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (I & B);split;[exact(rj_frame x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(placed_frame_buffer(state_frame y)ev);rewrite SF;exact B. }
set(en_d:=dispatch_entry a(n2w 255)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 255)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start (function_body(simple2_decl 255))h ->
state_frame h=state_frame a ->evaluate(function_body(simple2_decl 255),h)=(r,y) ->finish_or_error r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X & C & Obs) & Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 255 _ _ ret(simple2_route 255 (or_intror(or_introl eq_refl)))(simple2_fn 255 (or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 255 _ _ exn(simple2_route 255 (or_intror(or_introl eq_refl)))(simple2_fn 255 (or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Pcl z u eq_refl (Transfer z _ Run eq_refl))as((Xu & Cu & Ou) & Bu).
assert(Mu:mapped u)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(caught_reserved a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(caught_handler_body u out exn(proj1 Mu)Er Handler)as(err & ls & z' & v & -> & Arg & Exc & End).
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
change(placed_frame_buffer(state_frame out)ev);rewrite End.
exact(exception_buffer (set_locals ls(dec_clock u)) z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End Qz24c0.

Module Qz24c1.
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

Import Qze6b Qz4f5 Qz1a8 Qz2212 Qz105f Qz1af7 Qz3 Qz1c1f Qz4a Qz2c8 Qz473 Qz1c19 Qz1c1b Qz1b51 Qz1715 Qz1984 Qz18 Qz186f Qzf72 Qz1374 Qz2ac Qz498 Qz123e Qz31e Qz81 Qz54 Qz55 Qz491 Qz1483 Qz5 Qz1c5d Qz1010 Qz173.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_flow {F}(h t o:state 64 F)root stack ev rec tail l bs tx msg fence first r lower:
mapped h ->nested_frames root stack((ev,rec)::tail) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
rj_inv o ev rec tail l bs tx msg fence first x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first z) ->
rj_inv o ev rec tail l bs tx msg fence first h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Write J Run Good Time.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E D B;exact(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N E D B)).
refine(mapped_lexical_check opcode h Q destruct_leaf destruct_calls M (fun x y _=>Transfer x y) _ _ destruct_checked r t J Run _).
- intros q Check x r0 z At Ix Body Flow.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz55.read_only Qz54.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r0 (lreach_code _ _ _ _ (proj1 M) At) Body)as Eq.
exact(Transfer x z Eq D Bt Ix).
+ destruct q;try discriminate Sq.
refine(rj_store_keep2 x z o root stack ev rec tail l bs tx msg fence first _ _ _ _ N Ix Body Flow).
unfold slot_write in *;destruct(frame_offset _)as[off|]eqn:E in Sq;[rewrite E|discriminate Sq].
apply andb_true_iff in Sq as[One Two];apply andb_true_iff;split;[apply orb_true_iff;right;exact One|exact Two].
- intros site f args Check Here x p ls rt r0 z L Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct Enter as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x)) z r0 (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _);exact(Transfer x z Eq D Bt Ix).
+ assert(K:stack_effect f=true \/f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund").
{ apply member_name_in in Gas;destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left|left|left|right;right|right;left];vm_compute;reflexivity. }
destruct K as[Se|[->| ->]].
* destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation opcode h root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz & Cz).
destruct(banked_stack_invocation opcode h o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_ & Oz).
exact(conj Lz(conj Cz Oz)).
* exact(slot3_invocation_rj opcode h o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ state_charge_leaves M N charge_lookup
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw charge_globals site args Here x p ls rt r0 z At Ix Enter Body Fl).
* exact(slot3_invocation_rj opcode h o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N credit_lookup
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw credit_globals site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Mask;subst f.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock x)) z ex (proj1 Mx) Body). }
pose proof Enter as(vs & A & Lookup & _).
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as Eb;subst p.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1(proj1(proj1 Ix)))).
pose proof(masked_actual_key(set_locals ls(dec_clock x))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev _(proj1 Mx)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame x(set_locals ls(dec_clock x))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock x))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros addr[X|[X|(j & Offset & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in Offset;intuition lia);cbn in Offset;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
exact Iz.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet Enter Body Fl)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here Enter)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Into Run Body)as Bound.
exact(Write site f args x p ls rt v z W L Here Ix Enter Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz24c1.

Module Qz24c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1cfe Qz3 Qz2b5 Qz1387 Qzde Qz2c8 Qz11ff Qz473 Qz1c19 Qz18 Qze67 Qz498 Qz81 Qz5 Qz1577.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2143 Qz2273 Qz1bf7 Qz1bf4 Qz1 Qz3b9 Qz4a Qzfb0 Qz497 Qz3c7 Qz49a Qz3c3 Qzd4 Qz8b1 Qzef Qz612 Qz123e Qze89 Qz1b51 Qz186f Qz1aee Qz55 Qz54 Qz479.
Import SourceSemantics.
Import list.

Lemma entered_state_amount {F}(s:state 64 F) f xs p ls rt:
code s=guest_table ->(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
Qz81.entry_call s f xs p ls rt ->
exists amount,has_word(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names (vs & Args & L & Tick).
assert(Fn:exists b,FLOOKUP guest_table f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(function_body guestFn_credit_state_gas_refund)|exists(function_body guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:K in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in K as(_ & K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst end.
match goal with H: _=shape_of ?arg |- _=>destruct(shaped_one arg (eq_sym H)) as[w ->];exists w;reflexivity end.
Qed.

Lemma state_fee_meter {F}(x z:state 64 F) ev f args p ls rt r:
mapped x ->frame_record ev ->active_child x ev ->
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Kind En Run Flow.
pose proof(proj1 M)as C.
destruct(entered_state_amount x f args p ls rt C Kind En)as(w & A).
set(en:=set_locals ls(dec_clock x))in *.
destruct(gas_cell en ev 64)as[reg]eqn:R;destruct(gas_cell en ev 72)as[bank]eqn:B;destruct(gas_cell en ev 192)as[spill]eqn:S.
pose proof(frame_gas_slot_access en ev M Fr)as Dom.
destruct Kind as[->| ->].
+ assert(Q:evm_quiet_fn(strlit "credit_state_gas_refund")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Q En Run Flow)as(v & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En credit_lookup)as ->.
exact(refund_cannot_mint_credit en z ev reg bank spill w v C Ev A Dom (conj R(conj B S)) Run).
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1c19.charge_lookup)as ->.
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
* exact(saturated_charge_credit en z ev reg bank spill w ret C Ev A Dom (conj R(conj B S)) Run).
* change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(state_charge_exception_unchanged en z _ C Run)as Eq.
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
Qed.

Import Qze93 Qz1bf6 Qz2ac Qz31e Qze3 Qz1010.
Lemma sstore_frame_meter {F}(x z:state 64 F) ev rec site f args p ls rt r:
mapped x ->frame_record ev ->startup_stack x ev rec ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
calls_here site f args ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Stack Name Here En Run Flow.
assert(Cases:(neutral_stack_call f=true \/f=strlit "charge_gas") \/
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas")).
{ apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left;left|left;right|left;left|right;left|right;right];reflexivity. }
destruct Cases as[[T| ->]|T].
- pose proof(proj2(neutral_stack_invocation site x ev rec (spendable x ev) M Fr site f args T Here
x p ls rt r z (reached_root _ _) (conj Stack eq_refl) En Run Flow))as Eq;now rewrite Eq.
- exact(charge_nonincrease x z ev args p ls rt r M Fr (proj1 Stack) En Run Flow).
- exact(state_fee_meter x z ev f args p ls rt r M Fr (proj1 Stack) T En Run Flow).
Qed.
End Qz24c2.

Module Qz24c3.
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

Import Qz4f5 Qz1a8 Qz2212 Qz1bf6 Qz24c2 Qz105f Qzd4 Qz3 Qz3e4 Qz1387 Qz4a Qzde Qz50 Qz2c8 Qz8b1 Qz11ff Qz473 Qzeb Qz477 Qz1b3d Qz1715 Qz18 Qz186f Qze89 Qz2ac Qz4c6 Qz123e Qz31e Qz81 Qz54 Qz55 Qz491 Qz1483 Qz5 Qz1010 Qz3b9 Qz3c3 Qz190 Qz173.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_leaf_credit_word {F}(h x z:state 64 F) ev q r watch:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
destruct_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz55.read_only Qz54.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Lemma frame_credit {F}(x z:state 64 F) ev f args body ls rt o:
mapped x ->frame_record ev ->active_child x ev ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
Qz81.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(o,z) ->
finish_or_error o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Name En Run Flow.
pose proof(proj1 M)as C.
apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1387.pop_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame en z ev sp rv Ev Sp Run)as(_ & _ & Words).
unfold spendable,cell_nat,gas_cell;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
+ pose proof(pop_exception_memory en z tag exn C Run)as Eq.
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory en).
- exact(charge_nonincrease x z ev args body ls rt o M Fr Ev En Run Flow).
- assert(D:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One)))by(vm_compute;reflexivity).
assert(Q:evm_quiet_fn(strlit "pc_add")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Q En Run Flow)as(v & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(spendable z ev<=spendable en ev).
unfold spendable,cell_nat,gas_cell;rewrite !(fun i I J=>proj1(pc_add_keeps_slot en z ev v i I J Ev Run)) by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
- exact(state_fee_meter x z ev _ args body ls rt o M Fr Ev (or_introl eq_refl) En Run Flow).
- exact(state_fee_meter x z ev _ args body ls rt o M Fr Ev (or_intror eq_refl) En Run Flow).
Qed.

Theorem destruct_meter_flow {F}(h t:state 64 F) ev r lower:
mapped h ->active_child h ev ->frame_record ev ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h (fun u=>spendable u ev<=spendable h ev) destruct_leaf destruct_calls M _ _ _ destruct_checked r t (N.le_refl _) Run _).
- intros x y _ Eq _ _;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply(destruct_leaf_credit_word h x z ev q o _ C Active Fr Check L Body Flow).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->| ->];discriminate. }
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ exact(frame_credit x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow).
+ apply bool_decide_spec in Mask;subst f.
destruct En as(vs & _ & Look & _);set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs body ls rt Look en z ex (proj1 Mx) Body). }
assert(D:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell en ev i).
{ intros i I;unfold gas_cell;apply(proj2(to_address_masked_writes en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));rewrite frame_slot_offset by lia;lia. }
rewrite(spendable_fields en z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
pose proof(Write site f args x body ls rt v z W L Here En Body ltac:(lia))as Keep.
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- destruct r;exact Good || contradiction.
Qed.
End Qz24c3.

Module Qz24c4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz4f5 Qz1cfc Qz2212 Qz221c Qz221f Qz1cfd Qz182f Qze68 Qz3 Qz1 Qz1383 Qz1387 Qz4a Qz8b1 Qzc14 Qz11ff Qz1019 Qz18 Qz1374 Qze6a Qz18e Qz11fd Qz1011 Qz31e Qz81 Qz55 Qz679 Qz11fb Qz1828 Qz5 Qz1010.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import ListNotations.
Lemma paid_charge_frame {F}(m d:state 64 F) ev args:
mapped m ->active_child m ev ->
evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->
globals d=globals m /\forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay.
destruct(returning_local_call m d None _ _ Pay)as(p & ls & rt & v & z & En & Run & Eq & _).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1387.charge_lookup)as ->.
split;[exact(eq_trans(f_equal (@globals 64 _)Eq)(proj1(charge_gas_frame (set_locals ls(dec_clock m)) z ev v A Run)))|].
intros x H1 H2;rewrite(f_equal (@memory 64 _) Eq:memory d=memory z).
exact(proj2(charge_gas_frame (set_locals ls(dec_clock m)) z ev v A Run)x H1 H2).
Qed.

Lemma destruct_paid_heap {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site f args ->
List.In f destruct_writers ->
exists d,mapped d /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d /\
has_word d(strlit "beneficiary")(ev+n2w 240)%w /\
preserves_reservations h d bs tx msg fence first /\ (forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h destruct_paid d /\lreach destruct_paid d site x.
Proof.
intros M B At Here Kind.
apply lreach_seq_inv in At;destruct At as[[-> _]|[No|(s & Stat & Pop)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Stat with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack h s o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck M B Stat)as(Ms & Bs);clear Ck end.
apply lreach_deccall_inv in Pop;destruct Pop as[[-> _]|(p & ls & rt & v & z & En & Call & Sh & Rt & Mask)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
pose proof(destruct_pop s z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "bv")p ls rt v Ms Bs En Call)as B1.
set(u:=set_var (strlit "bv") v(set_locals(locals s)z))in *.
assert(M1:mapped u)by exact(mapped_preserved _ _ _ _ Call Ms).
apply lreach_deccall_inv in Mask;destruct Mask as[[-> _]|(p1 & ls1 & rt1 & v1 & z1 & En1 & Call1 & Sh1 & Rt1 & Read)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(destruct_mask u z1 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "beneficiary")_ p1 ls1 rt1 v1 M1 B1 En1 Call1)as(B2 & ->).
set(w:=set_var (strlit "beneficiary")(ValWord(ev+n2w 240)%w)(set_locals(locals u)z1))in *.
assert(M2:mapped w)by exact(mapped_preserved _ _ _ _ Call1 M1).
apply lreach_deccall_inv in Read;destruct Read as[[-> _]|(p2 & ls2 & rt2 & v2 & z2 & En2 & Call2 & Sh2 & Rt2 & Gas)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(reader_keep w z2 (strlit "is_warm_address") _ _ _ _ _ ltac:(vm_compute;reflexivity) (proj1 M2) En2 Call2)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Call2)as(D & _ & Byte & _).
apply Qz1019.lreach_dec in Gas;destruct Gas as[[-> _]|(cost & Cost & Ax)];[contradiction|].
set(y:=set_var (strlit "gas_cost")cost(set_var(strlit "warm")v2(set_locals(locals w)z2)))in *.
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ Call2 M2).
assert(Eq:memory_globals y=memory_globals w)by(change((memory z2,globals z2)=(memory w,globals w));now rewrite Mem,Gl).
pose proof(bal_inv_data o w y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq D Byte B2)as By.
assert(Ay:has_word y(strlit "beneficiary")(ev+n2w 240)%w).
{ unfold has_word,y,w;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);try reflexivity;congruence. }
apply lreach_seq_inv in Ax;destruct Ax as[[-> _]|[No|(m & Adj & Debit)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Adj with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack y m o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck My By Adj)as(Mm & Bm);clear Ck end.
assert(Am:has_word m(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Adj with evaluate(?q,_)=_=>unfold has_word;rewrite(keeps_local_sound (strlit "beneficiary")(q,y)ltac:(vm_compute;reflexivity) None m Adj(or_introl eq_refl));exact Ay end. }
apply lreach_seq_inv in Debit;destruct Debit as[[-> _]|[No|(d & Pay & Next)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Pay with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack m d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck Mm Bm Pay)as(Md & Bd);clear Ck end.
assert(Ad:has_word d(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Pay with evaluate(?q,_)=_=>unfold has_word;rewrite(keeps_local_sound (strlit "beneficiary")(q,m)ltac:(vm_compute;reflexivity) None d Pay(or_introl eq_refl));exact Am end. }
assert(Path:reached opcode h destruct_paid d).
{ assert(Shape:One=shape_of cost)by(cbn[eval]in Cost;injection Cost as <-;reflexivity).
lazymatch type of Stat with evaluate(?q,_)=_=>
lazymatch type of Pay with evaluate(?p,_)=_=>
lazymatch type of Adj with evaluate(?adj,_)=_=>
set(t3:=Seq p destruct_paid);
set(t2:=Seq adj t3);
set(t1:=Dec(strlit "gas_cost")One(panLang.Const(n2w 5000))t2);
set(t0:=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "beneficiary")]t1);
set(tm:=DecCall(strlit "beneficiary")One(strlit "to_address_masked")[Var Local(strlit "bv")]t0);
set(tp:=DecCall(strlit "bv")(Comb[One;One;One;One])(strlit "stack_pop")[]tm);
pose proof(lrs _ _ _ _ _ _ (lr0 _ _)(l_seqr q tp h s Stat))as P0;
pose proof(lrs _ _ _ _ _ _ P0(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Rt))as P1;
pose proof(lrs _ _ _ _ _ _ P1(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Call1 Sh1 Rt1))as P2;
pose proof(lrs _ _ _ _ _ _ P2(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Call2 Sh2 Rt2))as P3;
pose proof(lrs _ _ _ _ _ _ P3(l_dec _ _ _ _ _ _ Cost Shape))as P4;
pose proof(lrs _ _ _ _ _ _ P4(l_seqr adj t3 y m Adj))as P5;
exact(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ P5(l_seqr p destruct_paid m d Pay)))
end end end. }

destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Es:active_child s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:active_child u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:active_child m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
destruct(operand_words s ev (strlit "stack_pop") [] 1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I)as(PopG & PopW).
destruct(operand_words u ev (strlit "to_address_masked") _ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I)as(MaskG & MaskW).
assert(Hs:memory_globals s=memory_globals h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>
exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) h s _ (proj1 M) Stat) end. }
assert(Hm:memory_globals m=memory_globals y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>
exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) y m _ (proj1 My) Adj) end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(paid_charge_frame m d ev _ Mm Em Pay)as(PayG & PayW).
assert(Gd:globals d=globals h).
{ rewrite PayG,(f_equal snd Hm:globals m=globals y),(f_equal snd Eq:globals y=globals w).
exact(eq_trans MaskG(eq_trans PopG(f_equal snd Hs))). }
pose proof(f_equal fst Hm:memory m=memory y)as MemM.
pose proof(f_equal fst Hs:memory s=memory h)as MemS.

assert(Keep:forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc).
{ intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:operand_untouched ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(PayW loc (Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),MemM.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),MemS;reflexivity. }
exists d;refine(conj Md(conj Bd(conj Ad(conj _ (conj Keep (conj Path Next)))))).
intros owns Rtable;apply(runtime_tables_heap_frame h d bs tx msg fence first owns Rtable).
- exact(eq_trans(proj2 Md)(eq_sym(proj2 M))).
- destruct(evaluate_invariants _ _ _ _ Stat)as(_ & _ & S0 & _).
destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & S1 & _).
destruct(evaluate_invariants _ _ _ _ Call1)as(_ & _ & S2 & _).
destruct(evaluate_invariants _ _ _ _ Adj)as(_ & _ & S3 & _).
destruct(evaluate_invariants _ _ _ _ Pay)as(_ & _ & S4 & _).
exact(eq_trans S4(eq_trans S3(eq_trans Byte(eq_trans S2(eq_trans S1 S0))))).
- intros;now rewrite Gd.
- intros;apply Keep;now left.
Qed.
End Qz24c4.

Module Qz24c5.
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
Import Qz1c5b Qz1cfc Qz229a Qz221b Qz2212 Qz2245 Qz2220 Qz24c4 Qz221f Qz22eb Qz226f Qz2270 Qz182f Qz105f Qz101e Qzd4 Qz3 Qz17c Qz1 Qz3e4 Qz1383 Qz19ce Qz44f Qz4a Qz8b1 Qz12bc Qz1852 Qz1019 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz3d2 Qz11fd Qz31e Qz81 Qz54 Qz55 Qz679 Qz11fb Qze3 Qz5 Qz1010 Qz1e Qz149 Qzd3 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Lemma readable_key_keep (s t:S) bs tx msg fence first addr:
preserves_reservations s t bs tx msg fence first ->readable_key bs tx msg fence first s addr ->
readable_key bs tx msg fence first t addr.
Proof.
intros Pass [K|K];[now left|right;exact(created_key_keep s t bs tx msg fence first addr Pass K)].
Qed.

Lemma readable_destruct_origin (h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site f args ->List.In f (List.tl destruct_writers) ->
exists y key,mapped y /\lookup_indexes y bs pl rows n bo arr tx log builder msg fence first /\
has_word y(strlit "beneficiary")(ev+n2w 240)%w /\has_word y(strlit "originator")key /\
readable_key bs tx msg fence first y key /\reached opcode h destruct_alive y /\lreach destruct_alive y site x.
Proof.
intros M Eq B (pm & key & Ptr & Cell & Key & Loc) Floor At Here In.
destruct(destruct_paid_heap h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here
(or_intror In))as(d & Md & Bd & Ad & Paid & Keep & Path & Next).
unfold destruct_paid in Next.
apply lreach_seq_inv in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(mapped_preserved _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N & (_ & _ & Obs) & ((Act & _) & R & _) & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Eu:active_child u ev).
{ unfold active_child in *.
lazymatch type of Warm with evaluate(?q,_)=_=>
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(q,d)(proj1 Md) eq_refl None u Warm);exact Act end. }
assert(Post:preserves_reservations d u bs tx msg fence first /\lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\
has_word u(strlit "beneficiary")(ev+n2w 240)%w /\gas_cell u msg 32=gas_cell d msg 32 /\
(forall p,w2n heap_limit<=w2n p ->memory u p=memory d p)).
{ destruct(ifskip_none _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(returning_local_call d u None _ _ Call)as(p & ls & rt & v & z & En & Run & End & Locals).
destruct(destruct_warm_entry d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & W & J & High).
split.
{ apply(preserve_reservations_trans d z u bs tx msg fence first);[|exact(preserve_reservations_frame z u bs tx msg fence first End)].
pose proof Md as Mx;pose proof Bd as Bx;pose proof Ad as Addr;rename x into laterx;rename Call into WarmCall;rename d into x,Run into Call.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
intros owns Rx;exact(proj1(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call owns (preserve_reservations_frame x y bs tx msg fence first eq_refl owns Rx))). }
split;[apply(lookup_indexes_data z);[exact J|exact(f_equal (@memory_globals _)End)|exact(f_equal (@memaddrs 64 _)End)|exact(f_equal (@be 64 _)End)]|].
split;[unfold has_word;rewrite Locals;exact Ad|].
unfold gas_cell;rewrite(f_equal (@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- split;[intros own Ia;exact Ia|]. exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(Pass & J & Au & Msg & High).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Pu:gas_cell u ev 112=panSem.Word pm).
{ unfold gas_cell;rewrite High,Keep,(f_equal (@memory 64 _)Eq:memory h=memory o);[exact Ptr|now right|].
change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cu:gas_cell u pm 32=panSem.Word key).
{ destruct Loc as[->|Top].
- rewrite Msg;unfold gas_cell;rewrite Keep,(f_equal (@memory 64 _)Eq:memory h=memory o);[exact Cell|left].
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Fit & Cap & _).
change(w2n hp<=scratchStart)in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;rewrite High;[rewrite Obs;[exact Cell|]|change(w2n heap_limit)with scratchStart;lia].
split;[now right|intro Bad;rewrite Bad,frame_slot_offset in Top by(pose proof(w2n_lt ev);lia);lia]. }
apply Qz1019.lreach_dec in Later;destruct Later as[[-> _]|(orig & LoadOrig & Alive)];[contradiction|].
assert(Arg:orig=ValWord key).
{ refine(loaded_word u _ (pm+n2w 32)%w key orig _ Cu LoadOrig).
pose proof(frame_slot_read u ev 112 pm Eu (scalar_frame_access u ev 112 Mu Fr ltac:(lia) eq_refl) Pu)as Get.
change(eval u(Op asm.Add[frame_slot 112;panLang.Const(n2w 32)])=Some(ValWord(pm+n2w 32)%w)).
cbn[eval extra.OPT_MMAP];rewrite Get;cbn;rewrite (proj1 WORD_ADD_0);reflexivity. }
subst orig.
exists (set_var(strlit "originator")(ValWord key)u),key.
split;[exact Mu|split;[apply(lookup_indexes_data u);[exact J|reflexivity|reflexivity|reflexivity]|]].
pose proof(readable_key_keep o u bs tx msg fence first key
(preserve_reservations_trans o h u bs tx msg fence first (preserve_reservations_frame o h bs tx msg fence first Eq)
(preserve_reservations_trans h d u bs tx msg fence first Paid Pass)) Key)as Ku.
refine(conj _ (conj _ (conj (readable_key_keep u (set_var(strlit "originator")(ValWord key)u) bs tx msg fence first key (preserve_reservations_frame u (set_var(strlit "originator")(ValWord key)u) bs tx msg fence first eq_refl) Ku) (conj _ Alive)))).
3:{ unfold destruct_paid in Path.
lazymatch type of Path with reached _ _ (Seq ?q (Dec ?name ?sh ?e ?tl)) _=>
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;
exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl)) end. }
- exact(has_word_set_other u u (strlit "originator") (strlit "beneficiary") (ValWord key) _ ltac:(discriminate) Au).
- exact(has_word_set_same u u _ _).
Qed.
Theorem readable_before_getter input ctxt initial k (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site f args ->List.In f (List.tl(List.tl destruct_writers)) ->lower<=clock x ->
exists z key,mapped z /\lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
has_word z(strlit "beneficiary")(ev+n2w 240)%w /\has_word z(strlit "originator")key /\
readable_key bs tx msg fence first z key /\reached opcode h first_getter z /\lreach first_getter z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(readable_destruct_origin h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f
M Eq B Loc Floor At Here (or_intror In))as(y & key & My & I & Addr & Orig & Key & Path & Next).
unfold destruct_alive in Next,Path.
apply lreach_deccall_inv in Next;destruct Next as[[-> _]|(p & ls & rt & v & u & En & Call & Sh & Shape & Later)].
{ destruct Here as[Bad _];destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate Bad. }
set(z:=set_var(strlit "alive")v(set_locals(locals y)u))in *.
assert(PathZ:reached opcode h first_getter z).
{ exact(reached_child _ _ _ _ _ _ Path(lchild_child _ _ _ _ (l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Shape))). }
assert(Bound:lower<=clock u)by(exact(N.le_trans _ _ _ Time (reached_clock _ _ _ _ (lreach_reached _ _ _ _ Later)))).
pose proof(enter_observed_call _ _ _ _ (strlit "is_account_alive") _ _ _ _ Path (conj eq_refl eq_refl) En)as Into.
pose proof En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 My),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as(((Pf & Rf & _) & _) & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(alive_lookup_effect input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Order Hi Fit eq_refl
(lookup_indexes_data y c _ _ _ _ _ _ _ _ _ _ _ _ I eq_refl eq_refl eq_refl))as Iu.
pose proof(lookup_indexes_data y c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:lookup_key c bs tx (ev+n2w 240)%w)by(left;exact(conj Hi Fit)).
destruct(key_facts_of_lookup c bs tx _ (proj2(proj2 Ic)) Mode)as(Tk & Bl).
assert(Pass:preserves_reservations y z bs tx msg fence first).
{ apply(preserve_reservations_trans y u z bs tx msg fence first);[|exact(preserve_reservations_frame u z bs tx msg fence first eq_refl)]. intros owns Ry.
exact(proj1(alive_relocation input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tk Bl eq_refl (proj1 Ic) owns (preserve_reservations_frame y c bs tx msg fence first eq_refl owns Ry))). }
pose proof(readable_key_keep y z bs tx msg fence first key Pass Key)as Kz.
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(lookup_indexes_data u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(conj _ (conj _ (conj Kz(conj PathZ Later))))).
- exact(has_word_set_other y u (strlit "alive") (strlit "beneficiary") v _ ltac:(discriminate) Addr).
- exact(has_word_set_other y u (strlit "alive") (strlit "originator") v _ ltac:(discriminate) Orig).
Qed.
End Qz24c5.

Module Qz24c6.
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
Import Qz1280 Qz221a Qz2219 Qz22f3 Qz12af Qz3 Qz1 Qz1d00 Qz44f Qz23 Qz12bc Qz1c50 Qz127e Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz129a Qz203d Qze3 Qze97 Qz12ad Qz5 Qz1e Qz8f2 Qz6a5 Qz1295.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem local_resident_indexes input ctxt s0 k s t rv key lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_get_account_optional in
reached Qz1e.entry_call start main s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys U P Time Floor Low (R & C & Idx) Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=block_key_address bs).
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first main s Ms
(fun x=>linked_code_cache x tx buf /\read_indexes x bs tx) _ _ _ _ s t key rv (reached_root _ _) R Tk Bk Addr Run (conj C Idx)).
- intros x y _ E (A & B);exact(conj(linked_cache_state_frame x y _ _ E A)(read_indexes_state_frame x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark (Cache & _ & Bl).
pose proof(account_read_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf
(Build_record_table 8 20 24 32) "addr" a Rm Cache (or_introl eq_refl) eq_refl Mx A Mark)as Cy.
pose proof(transaction_read_keeps_block_index x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" a Rm Bl (or_introl eq_refl) Mx A Mark)as By.
destruct(returning_transaction_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 a (or_introl eq_refl) ltac:(cbn;lia) Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark (Cache & Ac & _).
pose proof(block_mark_keeps_account_index x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(block_account_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(returning_block_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read (Cache & Index).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Read)as End.
exact(scoped_witness_read_indexes input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first buf v
D (Qze3.reached_trans _ _ _ _ _ _ Sys Hit) U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.

Theorem local_resident_records input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=records_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@records_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (records_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(records_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I (conj T (call_records_read x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T (or_introl eq_refl) (or_introl eq_refl) Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I (conj T (call_records_block x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(records_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qz24c6.

Module Qz24c7.
Import SourceSemantics Parameters.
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
Import Qz1c5b Qz1280 Qz21de Qz229a Qz220e Qz182f Qz24c6 Qz22f6 Qz3 Qz1 Qz44f Qz1287 Qz127e Qz186f Qzdf7 Qz5d5 Qz81 Qz12b1 Qz129a Qzf19 Qze3 Qze99 Qze97 Qz5 Qz1e Qz8f2 Qz159 Qzddd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem created_local_getter input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->read_indexes s bs tx ->
storage_key_order bs tx ->has_word s(strlit "addr")target ->created_key s bs tx msg fence first target ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache t tx buf /\read_indexes t bs tx /\
preserves_reservations s t bs tx msg fence first /\call_records s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache u tx buf /\read_indexes u bs tx /\
preserves_reservations s u bs tx msg fence first /\call_records s u tx msg).
change(R t).
refine(returning_account_frame_k input ctxt s0 k(function_body guestFn_get_account)s s t ret R D At(reached_root _ _)
(conj Tables(conj C(conj Idx(conj(fun _ V=>V)(call_records_frame s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu & Own & Rec).
exact(conj(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)
(conj(linked_cache_state_frame u v _ _ E Cu)(conj(read_indexes_state_frame u v _ _ E Iu)
(conj(fun X H=>preserve_reservations_frame u v bs tx msg fence first E X(Own X H))
(call_records_trans s u v tx msg Rec (call_records_frame u v tx msg E)))))).
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu & Own & Rec)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold heap_ptr_at in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(linked_cache_older_words u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ split;[exact(read_indexes_block_words u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(relocation_heap u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(call_records_trans s u v tx msg Rec (call_records_heap u v bs pl rows n bo arr tx log builder msg fence first hp Ru
(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF) Hb (table_memory_domain _ _ _ _ HF)
(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re & Ce & Ie & Own & Rec)OptRun.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(created_key_reads en bs tx msg fence first target (created_key_keep s en _ _ _ _ _ _ Own Mode) Ie)as(Tx & Bl).
destruct(local_resident_indexes input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia) Sponge ltac:(unfold storage_key_order in Order;lia) (conj Re(conj Ce Ie)) Tx Bl (AddrP target Addr) OptRun)
as(Rl & Cl & Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+ intros X H;exact(resident_reservations input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia) Sponge target Tx Bl (AddrP target Addr) Re X(Own X H)).
+ exact(call_records_trans s en last tx msg Rec (proj2(local_resident_records input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia) Sponge target Tx Bl (AddrP target Addr) Re))).
Qed.
End Qz24c7.

Module Qz24c8.
Import Parameters.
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
Import Qz1c5b Qz221a Qz21de Qz229a Qz24c7 Qz2221 Qz2244 Qz22eb Qz225e Qz182f Qz105f Qz2f2 Qz3 Qz1 Qz44f Qz12bc Qz18 Qzdf7 Qz5d5 Qz31e Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics.


Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Lemma readable_getter_result input ctxt initial k (x z:S) key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot site x ->calls_here site(strlit "get_account")[Var Local(strlit "originator")] ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped x ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
has_word x(strlit "originator")key ->readable_key bs tx msg fence first x key ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
Qz81.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
preserves_reservations x z bs tx msg fence first /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\heap_in_range z /\call_records x z tx msg.
Proof.
intros D boot Visit Here U P M I Orig Key Floor Order En Call Time.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Orig;rewrite Orig in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
destruct Key as[Key|Created].
2:{ destruct(created_local_getter input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor (proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic)) Order eq_refl
(created_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Created) Call)
as(Post & Cache & Ix & Pass & Records).
split;[exact(preserve_reservations_trans x c z bs tx msg fence first (preserve_reservations_frame x c bs tx msg fence first eq_refl) Pass)|].
split;[exact(conj Post(conj Cache Ix))|split;[|exact(call_records_trans x c z tx msg (call_records_frame x c tx msg eq_refl)Records)]].
destruct Post as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
}
assert(Mode:lookup_key c bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R & Cache & Ix).
destruct(key_facts_of_lookup c bs tx key Ix Mode)as(Tx0 & Bl0).
split.
{ intros owns X;exact(proj1(account_relocation input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 eq_refl R owns (preserve_reservations_frame x c bs tx msg fence first eq_refl owns X))). }
split;[exact(getter_cache_key input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order eq_refl Mode Call)|].
destruct(key_facts_of_lookup c bs tx key Ix Mode)as(Tx & Bl).
destruct(account_records_effect input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx Bl eq_refl R)as(Post & Records).
split;[|exact(call_records_trans x c z tx msg (call_records_frame x c tx msg eq_refl)Records)].
destruct Post as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End Qz24c8.

Module Qz24c9.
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
Import Qz4f5 Qz1cfc Qz21be Qz21de Qz1453 Qz2212 Qz2245 Qz24c8 Qz24c5 Qz2246 Qz1cfe Qz22eb Qz19ed Qz182f Qz2143 Qz101e Qz2f2 Qz3 Qz17c Qz1 Qz144e Qz3e4 Qz1383 Qz19ce Qz44f Qzde Qz8b1 Qz12bc Qz1454 Qz1b3d Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz11fd Qz1e9f Qz31e Qz81 Qz54 Qz11fb Qze3 Qz5 Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Example second_checked:contextual_prefix_check (fun _=>false) second_branch second_calls before_second=true.
Proof. vm_compute;reflexivity. Qed.

Lemma readable_operand (x y:S) bs tx msg fence first key:
operand_heap x y ->readable_key bs tx msg fence first x key ->readable_key bs tx msg fence first y key.
Proof.
intros Operand.
apply(readable_key_regions bs tx msg fence first x y key).
apply(regions_operand x x y bs tx msg fence first Operand).
intros owns R;exists owns;auto.
Qed.

Lemma second_getter_readable (y x:S)ev bs tx msg fence first key site args:
mapped y ->frame_record ev ->active_child y ev ->
readable_key bs tx msg fence first y key ->
has_word y(strlit "originator")key ->lreach before_second y site x ->calls_here site(strlit "get_account")args ->
readable_key bs tx msg fence first x key.
Proof.
intros M Fr Ev I Orig At Here.
set(P:=fun u:S=>readable_key bs tx msg fence first u key).
assert(Move:forall s t:S,state_frame t=state_frame s ->P s ->P t).
{ intros s t E Is;exact(readable_key_keep s t bs tx msg fence first key (preserve_reservations_frame s t bs tx msg fence first E) Is). }
assert(K:keeps_key(strlit "ev")leaves_active before_second=true)by(vm_compute;reflexivity).
assert(Calls:lexical_frame_calls before_second y P second_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Hit))as Mu.
apply(Move z (state_frame z) eq_refl).
refine(readable_operand u z bs tx msg fence first key _ (Move (state_frame u) u eq_refl Pre)).
apply orb_true_iff in Name as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u)) z _ (proj1 Mu) Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) K Hit))Ev)as Eu.
exact(sstore_frame_call u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(first_mark_run second_branch (strlit "get_account") before_second
second_phrase y x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ y P (fun _=>false) second_branch second_calls _ _ _ _ (proj1 M)
ltac:(intros p Bad;discriminate) Calls Prefix second_checked (lr0 _ _) (Move y (state_frame y) eq_refl I))as Ready.
assert(Keep:has_word x(strlit "originator")key).
{ unfold has_word;rewrite(lreach_lkeep (strlit "originator") before_second y site x ltac:(vm_compute;reflexivity) At);exact Orig. }
unfold second_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(Qz1e9f.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(Move (state_frame mid) mid eq_refl Ready).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Theorem readable_getter_inputs input ctxt initial k (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
exists key,readable_key bs tx msg fence first x key /\
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
has_word x(strlit "originator")key /\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock z<=clock x-1)in T;lia. }
destruct(readable_before_getter input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here (or_introl eq_refl) Tx)as(y & key & My & I & Addr & Orig & Key & Path & Next).
exists key;assert(Ready:readable_key bs tx msg fence first x key /\lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
has_word x(strlit "originator")key /\args=[Var Local(strlit "originator")]).
{ unfold first_getter in Next,Path.
apply lreach_deccall_inv in Next;destruct Next as[[-> ->]|(p & l0 & ret & val & u & E & Run & Sh & Shape & Later)].
- exact(conj Key(conj I(conj Orig(eq_sym(proj2 Here))))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in *.
assert(Rw:reached opcode h before_second w).
{ exact(reached_child _ _ _ _ _ _ Path(lchild_child _ _ _ _ (l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(reached_clock _ _ _ _ (lreach_reached _ _ _ _ Later)))).
destruct(readable_getter_result input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first
_ p l0 ret val D (reached_trans _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl) U P My I Orig Key Floor Order E Run Tu)as(Pass & Iu & _).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Ev:active_child w ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
split.
{ exact(second_getter_readable w x ev bs tx msg fence first key site args
(path_mapped _ _ _ _ M Rw) Fr Ev
(readable_key_keep y w bs tx msg fence first key (preserve_reservations_trans y u w bs tx msg fence first Pass
(preserve_reservations_frame u w bs tx msg fence first eq_refl)) Key)
(has_word_set_other y u (strlit "oa")(strlit "originator")val _ ltac:(discriminate) Orig) Later Here). }
exact(second_getter_site w x ev bs pl rows n bo arr tx log builder msg fence first key site args
(path_mapped _ _ _ _ M Rw) Fr Ev (lookup_indexes_data u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(has_word_set_other y u (strlit "oa")(strlit "originator")val _ ltac:(discriminate) Orig) Later Here). }
exact Ready.
Qed.

Theorem readable_getter_sites input ctxt initial k (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
preserves_reservations x z bs tx msg fence first /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\heap_in_range z /\call_records x z tx msg.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Where:reached Qz1e.entry_call boot site x)by(exact(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ At))).
destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Time)as(key & Key & Ix & Ax & ->).
exact(readable_getter_result input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D Where Here U P (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Ix Ax Key Floor Order En Call Time).
Qed.
End Qz24c9.

Module Qz24ca.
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
Import Qz4f5 Qz1453 Qz2245 Qz24c8 Qz24c5 Qz24c9 Qz2246 Qz2247 Qz1cfe Qz22eb Qz19ed Qz182f Qz2143 Qz105f Qz101e Qz3 Qz17c Qz1 Qz144e Qz3e4 Qz1383 Qz44f Qzde Qz2c8 Qz8b1 Qz12bc Qz1454 Qz1b3d Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz1e9f Qz31e Qz81 Qz54 Qz55 Qz11fb Qze3 Qz5 Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Definition getter_move_phrase:=Eval vm_compute in match first_mark_before_call move_mark (strlit "move_ether")
first_getter with Some p=>p|None=>Skip end.
Local Example getter_move_checked:contextual_prefix_check (fun _=>false) move_mark prior_calls first_getter=true.
Proof. vm_compute;reflexivity. Qed.

Lemma readable_before_move input ctxt initial k lower main start (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start first_getter h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,start))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
has_word h(strlit "originator")key ->
mapped h ->active_child h ev ->frame_record ev ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_key bs tx msg fence first h key ->
lreach first_getter h site x ->calls_here site(strlit "move_ether")args ->
readable_key bs tx msg fence first x key.
Proof.
intros D boot Sys Hit U P Time Floor Order Orig M Ev Fr Ih Key At Here.
set(R:=fun u:S=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\readable_key bs tx msg fence first u key).
assert(Move:forall s t:S,state_frame t=state_frame s ->R s ->R t).
{ intros s t E (Ix & K);exact(conj(lookup_indexes_data s t _ _ _ _ _ _ _ _ _ _ _ _ Ix
(f_equal (@memory_globals _)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E))
(readable_key_keep s t bs tx msg fence first key (preserve_reservations_frame s t bs tx msg fence first E) K)). }
assert(Ek:keeps_key(strlit "ev")leaves_active first_getter=true)by(vm_compute;reflexivity).
assert(Calls:lexical_frame_calls first_getter h R prior_calls).
{ intros q u f argv p ls rt Path H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Ek Path))Ev)as Eu.
apply(Move z (state_frame z) eq_refl).
pose proof(Move (state_frame u) u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ apply member_name_in in W.
assert(Get:f=strlit "get_account").
{ destruct W as[<-|[<-|[<-|[]]]];[exfalso|exfalso|reflexivity];refine(ncall_reach _ _ _ _ _ _ _ Path H);vm_compute;reflexivity. }
subst f.
assert(Args:argv=[Var Local(strlit "originator")]).
{ pose proof(allcalls_reach _ _ _ _ _ _ Path H)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst argv.
assert(Au:has_word u(strlit "originator")key).
{ unfold has_word;rewrite(lreach_lkeep (strlit "originator") first_getter h q u ltac:(vm_compute;reflexivity) Path);exact Orig. }
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _ Path))as Visit.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit H En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:E.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Into E Run)). }
destruct(readable_getter_result input ctxt initial k u z key lower bs pl rows n bo arr tx log builder msg fence first q p ls rt v
D (reached_trans _ _ _ _ _ _ Sys Visit) H U P Mu (proj1 Pu) Au (proj2 Pu) Floor Order En Run Bound)as(Pass & Iz & _).
exact(conj Iz(readable_key_keep u z bs tx msg fence first key Pass (proj2 Pu))). }
enough(O:operand_heap u z)by(exact(conj(indexes_operand u z bs pl rows n bo arr tx log builder msg fence first O (proj1 Pu))
(readable_operand u z bs tx msg fence first key O (proj2 Pu)))).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(binding_heap u ev (strlit "to_address_masked") argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u)) z _ (proj1 Mu) Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(conj(f_equal snd Eq)(conj Dom(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(sstore_frame_call u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(first_mark_run move_mark (strlit "move_ether") first_getter
getter_move_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h R (fun _=>false) move_mark prior_calls _ _ _ _ (proj1 M)
ltac:(intros p Bad;discriminate) Calls Prefix getter_move_checked (lr0 _ _) (Move h (state_frame h) eq_refl (conj Ih Key)))as Ready.
unfold getter_move_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(Qz1e9f.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(proj2(Move (state_frame mid) mid eq_refl Ready)).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End Qz24ca.

Module Qz24cb.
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
Import Qz1cfc Qz224e Qz229a Qz2434 Qz2212 Qz2245 Qz221f Qz24c5 Qz24c9 Qz2250 Qz2251 Qz2247 Qz24ca Qz22eb Qz182f Qz105f Qz101e Qz3 Qz17c Qz1 Qz3e4 Qz44f Qz4a Qz8b1 Qz1ebf Qz18 Qz186f Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Lemma readable_getter_transfer input ctxt initial k (x z:S) key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot site x ->calls_here site(strlit "get_account")[Var Local(strlit "originator")] ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped x ->indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
has_word x(strlit "originator")key ->readable_key bs tx msg fence first x key ->
w2n sponge_frontier<=w2n bs ->
Qz81.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D boot Visit Here U P M I Orig Key Floor En Call Time.
destruct Key as[Sep|Key].
{ exact(destruct_getter_transfer input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D Visit Here U P M I Orig Sep Floor En Call Time). }
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Orig;rewrite Orig in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
exact(proj1(creation_account input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v
D Into U P (indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl I)
eq_refl (created_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
Floor Call Time)).
Qed.

Theorem readable_move_input input ctxt initial k main start (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables h bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first /\
exists key,has_word x(strlit "originator")key /\readable_key bs tx msg fence first x key /\
has_word x(strlit "beneficiary")(ev+n2w 240)%w /\separated_block_account_key bs (ev+n2w 240)%w /\
args=[Var Local(strlit "originator");Var Local(strlit "beneficiary");Var Local(strlit "bal")].
Proof.
intros D boot Sys Hit U P M Eq B Loc Floor Order Time Init At Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
split.
2:{ destruct(readable_before_getter input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here (or_intror(or_introl eq_refl)) (Early _ _ At))
as(y & key & My & Iy & Addr & Orig & Ky & Path & Next).
assert(Ey:active_child y ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active Path)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
pose proof(readable_before_move input ctxt initial k lower main start y x ev bs pl rows n bo arr tx log builder msg fence first site args key
D Sys (reached_trans _ _ _ _ _ _ Hit Path) U P Time Floor Order Orig My Ey Fr Iy Ky Next Here)as Key.
exists key;refine(conj _ (conj Key(conj _ (conj Sep _)))).
- unfold has_word;rewrite(lreach_lkeep (strlit "originator") first_getter y site x ltac:(vm_compute;reflexivity) Next);exact Orig.
- unfold has_word;rewrite(lreach_lkeep (strlit "beneficiary") first_getter y site x ltac:(vm_compute;reflexivity) Next);exact Addr.
- pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Arg.
destruct Arg as[<-|[]];reflexivity. }
refine(transfer_before_move h x ev bs pl rows n bo arr tx log builder msg fence first site args M
(proj1(proj1(proj1(proj2(proj2 B))))) Fr Init _ At Here).
clear At Here x site args.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Into) R Call)). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
exact(destruct_warm_transfer x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables).
- destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(alive_transfer_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Sep eq_refl
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
- destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & _ & Ax & ->).
exact(readable_getter_transfer input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D (reached_trans _ _ _ _ _ _ Visit Atx) Here U P Mx Tables Ax Key Floor En Call Bound).
Qed.
End Qz24cb.

Module Qz24cc.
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
Import Qzd65 Qz2257 Qz220b Qz220e Qz182f Qz22f3 Qz22f6 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz1659 Qz203d Qze3 Qze97 Qz12ad Qz5 Qz670 Qz1e Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_record_frame input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
frozen_records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=frozen_records_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@frozen_records_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (frozen_records_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(frozen_records_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I (conj T (record_frame_read x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T (or_introl eq_refl) (or_introl eq_refl) Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I (conj T (record_frame_block x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(frozen_records_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.

Theorem resident_relocation input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
relocation_step s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)
as(Post & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);unfold contained_word in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.
End Qz24cc.

Module Qz24cd.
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
Import Qz1c5b Qz220f Qz220a Qz229a Qz2433 Qz2209 Qz220e Qz24cc Qz225b Qz3 Qz1 Qz318 Qz44f Qz319 Qz2db Qz12a0 Qz186f Qz5be Qz5d5 Qz7c1 Qze1 Qz81 Qz55 Qzc54 Qze3 Qz5 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_account_frames input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot getter s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\relocation_step s t bs tx msg fence first /\record_frame s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\relocation_step s u bs tx msg fence first /\record_frame s u tx msg).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(relocation_frame s s bs tx msg fence first eq_refl)(record_frame_data s s tx msg eq_refl))) _ _ _ _ Call).
- intros u w Frame (L & Own & Msg).
split;[exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(relocation_trans s u w bs tx msg fence first Own (relocation_frame u w bs tx msg fence first Frame))
(record_frame_trans s u w tx msg Msg (record_frame_data u w tx msg Frame))).
- intros u (((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next ((Live & Indexes & Ord & Links) & Own & Msg) F.
pose proof(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(relocation_trans s u w bs tx msg fence first Own (relocation_heap u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(record_frame_trans s u w tx msg Msg (record_frame_heap u w bs pl rows n bo arr tx log builder msg fence first hp Live
(proj1 Post) Before Dom Byte (fun a _=>Keep a))).
- intros en last rv At Fr Ad (L & Own & Msg) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(created_key_reads en bs tx msg fence first ca (created_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(Own X V)) Key)
(proj1(proj2 L)))as(Tx & Bl).
destruct(resident_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia) L Floor (Ad ca Addr) Tx Bl Opt)as(New & Words).
split;[exact New|split].
+ exact(relocation_trans s en last bs tx msg fence first Own (resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L))).
+ exact(record_frame_trans s en last tx msg Msg (proj2(resident_record_frame input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L)))).
Qed.

Local Abbreviation account:=(function_body guestFn_get_account).
Local Example account_heap_checked:check_marks [] account=true /\writes_other_heap account=true /\
excludes_site mem_init_mark after_memory_init account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem created_getter_transfer input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start account s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->created_key s bs tx msg fence first key ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
transfer_step s t bs tx msg fence first.
Proof.
intros D start At U P Run Time Floor Addr Range Tables.
destruct(creation_account_frames input ctxt initial k s t key lower bs pl rows n bo arr tx log builder msg fence first ret
D At U P Tables Addr Range Floor Run Time)as(Post & Own & Frame).
split;[exact Post|split;[|exact Own]].
destruct Tables as(R & Ix & _ & Links).
destruct R as(hp & _ & _ & _ & H & _ & Hi & _).
destruct account_heap_checked as(Marks & Pure & No).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ At)as C.
destruct(returning_marked_heap_floor account s t (w2n hp) ret C Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(top & Pt & Le & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(covered_frame s t tx msg hp top H Pt Le Dom Byte (marked_links s tx Links) Frame).
Qed.
End Qz24cd.

Module Qz24ce.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qz220f Qz220a Qz229a Qz220c Qz225c Qz220e Qz182f Qz225b Qz1839 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qz156f Qzd52 Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz55 Qzed2 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qzc08 Qzf79 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Open Scope N_scope.
Import panProps.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Theorem created_transfer_jset {F}(en s t:state 64 F)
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
transfer_step s t bs tx msg fence first.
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
split.
{ pose proof(runtime_resident_set z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(setter_layout_globals z last stop rv MapZ Stop Align Hi Eval)as(_ & top & Pt & _ & Le).
refine(covered_trans s z t tx msg _ (covered_trans z last t tx msg _
(covered_data last t tx msg (f_equal (@memory_globals F) End)(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)))).
+ refine(covered_frame s z tx msg hp stop Ptr Stop (proj1 Span) Domain Byte (marked_links s tx Links) _).
exact(record_frame_owned s z bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes
Tables (proj1 Layout) Ptr Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
+ destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
refine(covered_frame z last tx msg stop top Stop Pt (proj1 Le) D B
(marked_links z tx (fun spec I=>RowFrame spec I (Links spec I))) _).
exact(record_frame_peer z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv
(proj1 Layout) TablesLast Member ltac:(discriminate) ltac:(discriminate) Slot MapZ Tab Key Value Eval).
}
refine(relocation_trans s z t bs tx msg fence first _ (relocation_trans z last t bs tx msg fence first _
(relocation_frame last t _ _ _ _ _ End))).
- refine(relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & Keep & _).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
Qed.
End Qz24ce.

Module Qz24cf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz2262 Qz229a Qz24ce Qz2431 Qz2430 Qz2254 Qz225b Qz3 Qz1eb6 Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz5 Qz12ab Qz8f2 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69 Qz1eb8.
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


Theorem created_modify_commit {F}(en t:state 64 F)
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
transfer_step en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
transfer_step en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (transfer_trans en u v bs tx msg fence first Cov (transfer_data u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(created_key_keep en u bs tx msg fence first ca (fun X V=>proj1(proj2 Cov X V)) CK)as Held.
destruct(creation_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (transfer_trans en u v bs tx msg fence first Cov _))))).
exact(created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (transfer_trans en u v bs tx msg fence first Cov _))))).
exact(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).


Import Parameters.

Theorem readable_transfer_commit {F}(en z t:state 64 F)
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
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\transfer_step z t bs tx msg fence first.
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
exact Step.
- destruct(creation_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & High & Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key
Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End Qz24cf.

Module Qz24d0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz220f Qz2258 Qz220a Qz24cd Qz229a Qz24cf Qz2453 Qz2209 Qz225e Qz220e Qz182f Qz225b Qz3 Qz1eb6 Qz1 Qz150a Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz1ec6 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Open Scope N_scope.


Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem readable_transfer input ctxt initial k en fin value lower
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
R fin /\transfer_step en fin bs tx msg fence first.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(transfer_trans en x y bs tx msg fence first Word (conj _ (relocation_heap x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Old].
refine(covered_frame x y tx msg hp top Ptr Pt (proj1 Span)
Dom Byte (marked_links x tx Links) _).
exact(record_frame_heap x y bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
Ptr Dom Byte (fun a _=>Old a)).
- intros site args Here x body ls rt r y At (Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\transfer_step z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(covered_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(getter_relocation input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(created_getter_transfer input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz24d0.

Module Qz24d1.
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
Import Qz1e51 Qz1cfc Qz21de Qz2457 Qz24c5 Qz2253 Qz24cb Qz22eb Qz24d0 Qz182f Qz225b Qz105f Qz10d5 Qzd54 Qz2f2 Qz3 Qz17c Qz1 Qz450 Qz44f Qz1a9 Qz4a Qz32a Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz18 Qzdf7 Qz185e Qz2ac Qz5d5 Qz8eb Qze1 Qz31e Qz1d56 Qz81 Qz54 Qz55 Qze3 Qz5 Qz670 Qz12ab Qz1010 Qz1e Qz8f2 Qz6ac Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem readable_move_records input ctxt s0 k lower en v t bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start move en ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
heap_in_range t /\indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\transfer_step en t bs tx msg fence first /\call_records en t tx msg /\
(forall p,scratchStart<=w2n p ->returning_witness_read_cell move en p ->memory t p=memory en p).
Proof.
intros D start U P Pro Whole Cut Live Journal Sender Recipient SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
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
assert(Cell:contained_word msg 176 (msg+n2w 32)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(creation_move input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0)
as((Post & _ & _ & Fields) & _ & High & Same).
split.
- destruct Post as(hp & _ & _ & _ & H & A & L & BT & TF & FM & MF & FH & _).
exists hp;split;[exact H|split;[change(2701132496<=w2n block)in Sponge;unfold sourceBase;lia|auto]].
- destruct(readable_transfer input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0)as(Tables & Cov).
split;[exact Tables|split;[exact Cov|split;[|exact High]]].
split;[exact(Same _ Cell)|intros _;split;apply Fields;cbn[Qz8c5.tx_rows List.In];tauto].
Qed.

Theorem readable_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\transfer_step x z bs tx msg fence first /\call_records x z tx msg /\
(forall p,scratchStart<=w2n p ->returning_witness_read_cell body (set_locals ls(dec_clock x)) p ->memory z p=memory x p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
destruct(readable_move_records input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key (ev+n2w 240)%w
D U P Visit Call Bound (indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR)as(Range & Tables & Cov & Records & High).
exact(conj Range(conj Tables(conj (transfer_trans x y z bs tx msg fence first (transfer_data x y bs tx msg fence first eq_refl eq_refl eq_refl) Cov)
(conj (call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl)Records) High)))).
Qed.
End Qz24d1.

Module Qz24d2.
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
Import Qz1c5b Qz2ef Qz229a Qz2244 Qz22eb Qz2455 Qz3 Qz1 Qz12bc Qz18 Qz186f Qz185e Qze7 Qze1 Qze3e Qz81 Qz906 Qz203d Qz5 Qzab5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem readable_getter_watch input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
mapped s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_key bs tx msg fence first s key ->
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
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Tbl eq_refl eq_refl eq_refl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- assert(Mode:lookup_key en bs tx key).
{ destruct Sep as[Low|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first _ Ren Low)|now left]. }
destruct(key_facts_of_lookup en bs tx _ (proj2(proj2 Ren)) Mode)as(Tx & Bl).
exact(returning_optional_account_high _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit (proj1 Ren) Tx Key Floor Witness Get).
- destruct(created_key_reads s bs tx msg fence first key Own (proj2(proj2 Tbl)))as(Tx & _).
exact(resident_optional_watched _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit (proj1 Ren) (table_resident_key_frame s en tx 8 20 key eq_refl Tx) Key Floor Witness Get).
Qed.
End Qz24d2.

Module Qz24d3.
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
Import Qz1c5b Qz1cfc Qz224e Qz2267 Qz2258 Qz2268 Qz220a Qz24cd Qz229a Qz221f Qz24d1 Qz24c5 Qz24c9 Qz2250 Qz2249 Qz226b Qz2217 Qz24d2 Qz24cb Qz22eb Qz2269 Qz226a Qz225e Qz182f Qz225b Qz105f Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz1ebf Qz12bc Qze0 Qz18 Qz186f Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem readable_emit_branch_covered input ctxt initial k main start (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark emit_phrase x opcode h ->
forall addr,prefix_watch ev rec l addr ->indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first /\covered_step o x tx msg /\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At addr Watch.
destruct(header_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(indexed_transfer_tables_same_data o h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
enough (Both:indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first /\covered_step h x tx msg /\memory x addr=memory h addr).
{ destruct Both as(Rx & Cov & Kept);split;[exact Rx|split].
- exact(covered_trans o h x tx msg (covered_data o h tx msg (f_equal (@memory_globals _)Eq)
(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)) Cov).
- exact(eq_trans Kept (f_equal (fun u:S=>memory u addr) Eq)). }
refine(covered_emit_prefix h x ev bs pl rows n bo arr tx log builder msg fence first addr M
(proj1(proj1(proj1(proj2(proj2 B))))) Fr Init Place _ At).
clear At x.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Into) R Call)). }
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|Name].
{ destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj T (conj (proj1 Cov) (Keep addr High Safe))). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
split;[exact(destruct_warm_transfer x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(frozen_destruct_warm y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
split;[|exact(Keep addr High)].
exact(covered_frozen x y z _ v bs pl rows n bo arr tx log builder msg fence first (or_introl eq_refl) Mx eq_refl Tables Call Frame).
- destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
+ exact(alive_transfer_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Sep eq_refl
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
+ pose proof(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _ (proj1 Ty) (proj1(proj2 Ty)) Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj1(proj2 Ty)) Mode)as(Tx & Bl).
destruct(frozen_alive_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty))as(_ & Frame).
split;[|exact(header_alive y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx (proj1 Ty) Tx eq_refl High Safe Call)].
exact(covered_frozen x y z _ v bs pl rows n bo arr tx log builder msg fence first (or_intror eq_refl) Mx eq_refl Tables Call Frame).
- destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
split.
+ exact(readable_getter_transfer input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D (reached_trans _ _ _ _ _ _ Visit Atx) Here U P Mx Tables Ax Key Floor En Call Bound).
+ destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:transfer_step c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(covered_getter input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)
(getter_relocation input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(created_getter_transfer input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl
(created_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) K) Tc)). }
split;[exact(covered_trans x c z tx msg (covered_data x c tx msg eq_refl eq_refl eq_refl)(proj1 Cov))|].
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ic.
exact(readable_getter_watch input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) Mx Ic key
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
eq_refl High Safe Call).
Qed.

Theorem readable_emit_prefix_covered input ctxt initial k main start (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
forall addr,header_watch ev l addr ->covered_step o x tx msg /\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At Here addr Watch.
exact(proj2(readable_emit_branch_covered input ctxt initial k main start h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal (emit_site_branch h x site args At Here) addr (or_introl Watch))).
Qed.
End Qz24d3.

Module Qz24d4.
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
Import Qz1cfc Qz21de Qz220a Qz224d Qz221f Qz24d1 Qz24c9 Qz2266 Qz2207 Qz2206 Qz2217 Qz181e Qz24d3 Qz22eb Qz1f47 Qz1f39 Qz1f3a Qz8b7 Qz2f2 Qzd4 Qz3 Qz1369 Qz44f Qz1a9 Qz1376 Qz8b1 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz159.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem readable_destruct_after_getters input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.map strlit ["move_ether";"emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Writers Run.
refine(destruct_after_alive input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(readable_getter_sites input ctxt initial k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P (path_mapped _ _ _ _ M Hit) Eq
(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order At Here En Call Bound)as(_ & _ & Range & Records).
exact(conj Range(call_records_trans s x z tx msg Rx Records)).
Qed.

Theorem readable_destruct_after_move input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Writers Run.
refine(readable_destruct_after_getters input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(readable_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound)as(Range & _ & _ & Records & _).
exact(conj Range(call_records_trans s x z tx msg Rx Records)).
Qed.

Theorem readable_destruct_move_from_head input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
exact(readable_destruct_after_move input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal).
Qed.

Theorem readable_destruct_after_emit input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
full_packet s ev rec ->reserved_log s bs tx msg fence first ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
heap_in_range x ->call_records s x tx msg ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Res Setter.
refine(readable_destruct_move_from_head input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links _).
intros h site f args x body ls rt v z Hit Eq [<-|[<-|[]]] At Here Hx Rx En Call Bound.
2:{ exact(Setter h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound). }
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _ (or_introl eq_refl)) hp Ptr)as(top & _ & _ & Words).
pose proof(emit_layout_coverage s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(G:globals h=globals s)by exact(f_equal (@globals 64 _)Eq).
assert(Eh:active_child h ev)by(unfold active_child;rewrite G;exact Ev).
assert(Ph:heap_ptr_at h hp)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(destruct_emit_call input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post & Keep).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
Qed.

Theorem readable_destruct_from_prefix input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
(forall h site args x,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
heap_in_range x ->call_records s x tx msg ->
covered_step s x tx msg /\ (forall tab,gas_cell s ev 136=Word tab ->
forall p,deletion_log_cells s tab ev p ->memory x p=memory s p)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Prefix.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(readable_destruct_after_emit input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Log _).
intros h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(G:globals h=globals s)by exact(f_equal (@globals 64 _)Eq).
assert(Eh:active_child h ev)by(unfold active_child;rewrite G;exact Ev).
destruct(Prefix h site args x Hit Eq At Here Hx Rx)as(Cov & Cells).
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(Post & Keep & _).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
Qed.
End Qz24d4.

Module Qz24d5.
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
Import Qz1c5b Qz1cfc Qz224e Qz2258 Qz24cd Qz229a Qz221f Qz24d1 Qz24c9 Qz2250 Qz2249 Qz2247 Qz24cb Qz22eb Qz225e Qz226f Qz220e Qz2270 Qz182f Qz225b Qz105f Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz1ebf Qz12bc Qze0 Qz18 Qz186f Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz1377 Qze3 Qz5 Qz670 Qz12ab Qz1010 Qz1e Qz159 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem readable_relocated_branch input ctxt initial k main start (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark emit_phrase x opcode h ->
forall base len,relocated_segment o ev base len ->forall p,contained_word base len p ->memory x p=memory o p.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At base len Seg p Cell.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(indexed_transfer_tables_same_data o h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
destruct(proj1(proj2(proj1(proj2 Bo))))as(owns & Rt & Res).
destruct(Res ev rec (or_introl eq_refl) base len Seg)as(I & Above).
enough (Step:relocation_step o x bs tx msg fence first)by exact(proj2(Step owns Rt) base len I Above p Cell).
clear I Above Cell Seg base len p Res owns Rt.
set(Pred:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u /\relocation_step o u bs tx msg fence first).
refine(proj2(before_destruct_emit h x ev J M (proj1(proj1(proj1(proj2(proj2 B))))) Fr
(conj Init (relocation_frame o h _ _ _ _ _ Eq)) _ _ _ At)).
- intros u z E (T & A);split.
* exact(indexed_transfer_tables_same_data u z _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)T).
* exact(relocation_trans o u z _ _ _ _ _ A (relocation_frame u z _ _ _ _ _ E)).
- intros u z Op _ (T & A);split;[exact(transfer_operand u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G & Dm & Byte & W).
pose proof(proj1 T)as(hp & _ & _ & _ & H & Al & Cap & _).
refine(relocation_trans o u z _ _ _ _ _ A (relocation_heap u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
* unfold heap_ptr_at;now rewrite G.
* split;[apply N.le_refl|exact Cap].
* intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.

intros site x f args body ls rt z v At Here Name En Call (Tables & Prev).
enough (Both:Pred z /\relocation_step x z bs tx msg fence first)
by exact(conj(proj1 Both)(relocation_trans o x z _ _ _ _ _ Prev (proj2 Both))).
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Into) R Call)). }
destruct Name as[<-|Name].
{ destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj T (proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
split;[exact(destruct_warm_transfer x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
* exact(alive_transfer_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Sep eq_refl
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
* pose proof(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _ (proj1 Ty) (proj1(proj2 Ty)) Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj1(proj2 Ty)) Mode)as(Tx & Bl).
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty)).
+ destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
split.
* exact(readable_getter_transfer input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D (reached_trans _ _ _ _ _ _ Visit Atx) Here U P Mx Tables Ax Key Floor En Call Bound).
* destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:transfer_step c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(covered_getter input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)
(getter_relocation input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(created_getter_transfer input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl
(created_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) K) Tc)). }
exact(relocation_trans x c z _ _ _ _ _ (relocation_frame x c _ _ _ _ _ eq_refl) (proj2 Cov)).
Qed.
End Qz24d5.

Module Qz24d6.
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
Import Qz1c5b Qz1cfc Qz221f Qz24d1 Qz24c5 Qz24c9 Qz21f9 Qz2274 Qz2275 Qz226b Qz2244 Qz24d2 Qz22eb Qz226a Qz182f Qz105f Qzd4 Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz8b1 Qz1ebf Qz12bc Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem readable_destruct_read_words input ctxt initial k main start (o t:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,destruct_watch ev p ->memory z p=memory x p) ->
evaluate(frame_dispatch_call,o)=(None,t) ->
active_child t ev /\gas_cell t ev 112=gas_cell o ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory o x).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
refine(destruct_writer_words main start o t ev rec lower (proj1(proj1(proj1(proj1(proj2 Bo))))) Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(destruct_watch_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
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
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End Qz24d6.

Module Qz24d7.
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
Import Qz1cfc Qz21de Qz224d Qz2215 Qz2218 Qz224a Qz2276 Qz2206 Qz2249 Qz2217 Qz181e Qz24d4 Qz24d3 Qz24d5 Qz22eb Qz24d6 Qz1f47 Qz1f39 Qz1f3a Qz8b7 Qz2f2 Qzd4 Qz3 Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz319 Qze0 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz1377 Qze3 Qz5 Qz670 Qz1010 Qz1e.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->state_frame h=state_frame s ->
caller_path emit_mark emit_phrase mid opcode h ->
forall b len,relocated_segment s ev b len ->forall p,contained_word b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
heap_in_range x /\deletion_prefix s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
refine(before_deletion h x site args (fun u=>heap_in_range u /\deletion_prefix s u ev tx msg) Mh
_ _ _ At Here).
- intros u v Data Dom Be (Range & Pre).
split;[apply(same_heap_range u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(deletion_prefix_data s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _ (or_introl(or_introl eq_refl)))))as(top & _ & _ & _ & Hp & Al & Max & BT' & TF' & FM' & MF' & FH' & _).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _ (or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(deletion_cell_location s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' & len & Seg & Word)].
+ exact(proj2(proj2(Prefix p Watch))).
+ exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call (_ & Pre).
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv Trail Name))as Prefix.
pose proof(watch_header s u ev l Slot (fun p Watch=>proj2(proj2(Prefix p (or_introl Watch)))))as Header.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
exact(deletion_emit_call input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first q argv body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) Trail Name En Call Pre).
Qed.

Theorem readable_destruct_from_relocated input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->state_frame h=state_frame s ->
caller_path emit_mark emit_phrase mid opcode h ->
forall b len,relocated_segment s ev b len ->forall p,contained_word b len p ->
memory mid p=memory s p) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(readable_destruct_from_prefix input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h site args x Hit Eq At Here Hx Rx.
exact(proj2(readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep h site args x Hit Eq At Here)).
Qed.

Theorem readable_destruct_records input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
refine(readable_destruct_from_relocated input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h mid Hit Eq Path.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
exact(readable_relocated_branch input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path).
Qed.

Theorem readable_destruct_message_records input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg /\
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
split;[exact(readable_destruct_records input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)|].
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
refine(readable_destruct_read_words input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
Qed.
End Qz24d7.

Module Qz24d8.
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

Import Qz2ef Qze6b Qz1f51 Qz1f52 Qz20ab Qz1bf7 Qz21e9 Qz21e6 Qz165e Qzd4 Qz3 Qz1 Qz2ee Qz3c9 Qz1899 Qz188a Qzf98 Qz189f Qzfb0 Qz1a9 Qz4a Qzde Qz2c8 Qz1376 Qz8b1 Qz127b Qz1abc Qz473 Qz1b26 Qz477 Qz1b35 Qz1b27 Qz1b38 Qz1b2b Qz18 Qz1374 Qz67 Qz2c Qz1b1e Qz1350 Qz2ac Qz10 Qz1011 Qz20a7 Qz31e Qz81 Qz479 Qz54 Qz55 Qz3ab Qz165f Qze3 Qz5 Qz1368 Qz1e Qzc Qz12c1 Qz1895 Qze63 Qz173 Qz63 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* Track the saved output words beyond the 64-byte link prefix. *)
Definition saved_log_watch (ev rec a:word 64):=
(exists off,off<104 /\a=(rec+n2w off)%w) \/w2n ev<=w2n a.

Lemma saved_log_watch_owned {F}(s:state 64 F) ev rec:
frame_record ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
owned_merge_log s ev(saved_log_watch ev rec).
Proof.
intros Fe Rlo (tab & keys & nodes & ord & cap & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<104 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply frame_slot_offset;cbn in I;change(dimword 64)with 18446744073709551616 in *;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1 & S2).
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[(off & Off & E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in * by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+ destruct(S2 Low (c-1)ltac:(lia))as((hp & _ & End & Limit) & _).
change(w2n heap_limit)with scratchStart in Limit;lia.
+ specialize(S1 High);lia.
- lia.
Qed.

Lemma saved_header {F}(s t:state 64 F)ev rec l:
owned_merge_log s ev(saved_log_watch ev rec) ->gas_cell s ev 88=panSem.Word l ->
gas_cell t ev 88=panSem.Word l ->
(forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i) ->
owned_merge_log t ev(saved_log_watch ev rec).
Proof.
intros (l0 & data & count & cap & Old & (V0 & V8 & V16) & Rest) L T Keep.
rewrite L in Old;injection Old as <-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.



Definition log_slot {F}(en:state 64 F) ev rec l a (s:state 64 F):=
log_meter en ev rec l s /\owned_merge_log s ev(saved_log_watch ev rec) /\memory s a=memory en a.

Lemma log_slot_calls {F}(start en:state 64 F) ev rec l a:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->
forall site f args,log_boundary f=true ->calls_here site f args ->
preserves_invocation(function_body guestFn_op_log)en(log_slot en ev rec l a)site f args.
Proof.
intros Ms Root M Fe Gap Slot site f args B Here x p ls rt r t At (Meter & Own & Old) Enter Body Fl.
pose proof(log_meter_calls start en ev rec l Ms Root M Fe Gap site f args B Here x p ls rt r t At Meter Enter Body Fl)as Mt.
split;[exact Mt|].
destruct Meter as((Sx & (Low & _) & Pl & L) & Bf & Ba & _).
pose proof(proj2(proj2(proj2(proj1 Mt))))as Lt.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Header:(forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell x l i) ->owned_merge_log t ev(saved_log_watch ev rec))
by exact(saved_header x t ev rec l Own L Lt).
assert(Same:memory t=memory x ->owned_merge_log t ev(saved_log_watch ev rec) /\memory t a=memory en a).
{ intro Mem;split;[apply Header;intros;unfold gas_cell;now rewrite Mem|now rewrite Mem]. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->owned_merge_log t ev(saved_log_watch ev rec) /\memory t a=memory en a).
{ intros Name.
assert(Se:stack_effect f=true)by(destruct Name as[->|[->| ->]];reflexivity).
split.
2:{ exact(proj2(saved_writer_cell _ en ev rec a _ M Fe Gap (or_introl(proj2(proj2 Slot))) site f args Se Here x p ls rt r t At(conj Sx Old) Enter Body Fl)). }
apply Header.
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:kept_class ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:bank_apart x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(packet_stack_writer _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
}
apply member_name_in in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(reader_keep x t _ args p ls rt r log_reader_names(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(safe_entry_no_err _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & _ & _ & _ & _ & Mem & G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in *.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
destruct Slot as(Lo & Hi & _).
split.
+ apply Header;intros i I;unfold gas_cell.
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);cbn in I;intuition lia).
apply Hz;[lia|..];intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;cbn in I;intuition lia.
+ rewrite <-Old;apply Hz;[exact Lo|..];intro Eq;subst a;rewrite Off in Hi by lia;lia.
- exact(Same(proj1(reader_keep x t _ args p ls rt r static_check_reader(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.

Lemma log_slot_high {F}(en x t:state 64 F) ev rec l a:
frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->globals t=globals x ->
(forall b,scratchStart<=w2n b ->memory t b=memory x b) ->
log_slot en ev rec l a x ->log_slot en ev rec l a t.
Proof.
intros Fe Gap (Lo & _) G K (Meter & Own & Old).
pose proof(log_meter_high en x t ev rec l Fe Gap G K Meter)as Mt.
pose proof(executing_stack_floor x ev rec (proj1(proj1 Meter)))as Low.
destruct(proj2(proj1 Meter))as((H & _) & _ & L).
split;[exact Mt|split;[|rewrite K by lia;exact Old]].
refine(saved_header x t ev rec l Own L (proj2(proj2(proj2(proj1 Mt)))) _).
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I;apply K;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;intuition lia);lia.
Qed.

Lemma log_slot_body {F}(start en:state 64 F)ev rec l nt gas height a:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word en(strlit "ntopics")nt ->w2n nt<=4 ->saved_slot ev rec a ->
active_child en ev ->guest_arenas en ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->w2n gas<=200000000 ->
preserves_phrase(function_body guestFn_op_log)en(log_slot en ev rec l a)(function_body guestFn_op_log).
Proof.
intros Ms Root M Fe Gap Nt Bound Slot Ev (hp & fp & sp & (H & _) & (_ & Hi & _)) Height G Gas.
assert(Al:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(log_body_rule_ev en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(log_slot_high en x y ev rec l a Fe Gap Slot (f_equal snd Eq)
(fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(log_slot_high en x y ev rec l a Fe Gap Slot Eq(fun a A=>Keep a(or_intror A))).
- exact(log_slot_calls start en ev rec l a Ms Root M Fe Gap Slot).
- intros x r y R Lx Run Flow.
destruct(reached_log_append en x y _ ev r M (proj1(proj1(proj1(proj1(proj1 Lx))))) R Run Flow)
as(u & z & entry & rv & E & Lg & Mu & Pre & Exec & Post).
assert(Lu:log_slot en ev rec l a u)by(change(log_slot en ev rec l a(state_frame u));rewrite Pre;exact Lx).
change(log_slot en ev rec l a(state_frame y));rewrite Post.
destruct Lu as(Meter & Own & Old).
split;[exact(append_meter en u z ev rec l entry rv Mu Fe Gap E Lg Meter Exec)|].
pose proof(executing_stack_floor u ev rec (proj1(proj1 Meter)))as Rlo.
destruct(proj1(proj2(proj2 Meter)))as(cursor & fb & sb & (Hc & _) & (_ & Lim & _)).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Band:forall b,saved_log_watch ev rec b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b[(i & I & ->)|Hi'];right;[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
destruct(append_scratch_protected u z ev entry cursor rv (saved_log_watch ev rec) Mu Fe Hc Lim Band
ltac:(right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia) Own E Lg Exec)as(T & Keep).
split;[exact T|rewrite <-Old;apply Keep;left;destruct Slot as(_ & _ & i & I & ->);exists i;split;[lia|reflexivity]].
Qed.

Local Opaque dispatcher.
Theorem log_slot_dispatch {F}(start a out:state 64 F) root stack ev rec tail l op gas height addr:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->saved_slot ev rec addr ->handler_outside ev rec addr ->evaluate(frame_dispatch_call,a)=(None,out) ->
memory out addr=memory a addr.
Proof.
intros Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Slot Hand Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>executing_stack_state z ev rec /\memory z addr=memory a addr).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF(B & G);split;[exact(executing_stack_data x y ev rec(f_equal (@memory_globals _)SF)B)|now rewrite(f_equal (@memory 64 F)SF:memory y=memory x)]. }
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
pose proof(log_slot_body start en ev rec l _ gas height addr Ms Root Men Fe Gap Nt Nb Slot Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
pose proof(saved_log_watch_owned en ev rec Fe (executing_stack_floor en ev rec Sen)(proj1 Pen))as Own.
destruct(PP en o zz(reached_root _ _)(conj L0(conj Own eq_refl))Body Lf)as(((Sz & _) & _) & _ & Keep).
split;[exact Sz|now rewrite Keep,Mem]. }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out (n2w op) kk(proj1 M)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as(((Ev & Cur & Empty & _) & _) & Keep).
pose proof(mapped_preserved _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & K).
rewrite(f_equal(@memory 64 F)End:memory out=memory u),(K addr Hand);exact Keep.
Qed.
End Qz24d8.

Module Qz24d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz1a8 Qz2212 Qz21f9 Qz24d8 Qz2273 Qz105f Qz3 Qz3c9 Qz3e4 Qz1a9 Qz4a Qzde Qz50 Qz2c8 Qz8b1 Qz473 Qz1b3d Qz1715 Qz18 Qz186f Qz2ac Qz123e Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qz491 Qz1483 Qz5 Qz1010 Qz173.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).



Definition saved_destruct_word (ev rec a:word 64):=
((exists i,i<=96 /\a=(rec+n2w i)%w) \/ a=(ev+n2w 168)%w \/ a=(ev+n2w 176)%w) /\
a<>(rec+n2w 32)%w.

Lemma saved_destruct_bounds ev rec a:
frame_record ev ->w2n rec+104<=w2n ev ->saved_destruct_word ev rec a ->
w2n rec<=w2n a /\(w2n a+8<=w2n rec+104 \/w2n ev<=w2n a) /\
saved_log_watch ev rec a /\handler_outside ev rec a /\sstore_word ev a /\w2n a+8<=w2n ev+240.
Proof.
intros (_ & Roof & _) Gap (Loc & Diff);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:w2n rec<=w2n a /\w2n a+8<=w2n rec+104 \/w2n a=w2n ev+168 \/w2n a=w2n ev+176).
{ destruct Loc as[(i & I & ->)|[->| ->]];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|rewrite Off by lia|rewrite Off by lia];lia. }
split;[lia|split;[lia|split]].
- destruct Loc as[(i & I & ->)|[->| ->]];[left;exists i;split;[lia|reflexivity]|right;rewrite Off by lia;lia|right;rewrite Off by lia;lia].
- split;[split;[|exact Diff]|split;[|lia]];intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia.
Qed.

Theorem destruct_clear_flow {F}(h t:state 64 F) ev r lower a:
mapped h ->active_child h ev ->frame_record ev ->sstore_word ev a ->w2n a+8<=w2n ev+240 ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z a=memory x a) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->memory t a=memory h a.
Proof.
intros M Ev Fr Slots MaskRange Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h (fun u=>memory u a=memory h a) destruct_leaf destruct_calls M _ _ _ destruct_checked r t eq_refl Run _).
- intros x y _ Eq _ _;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(eq_trans _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz55.read_only Qz54.read_only];try reflexivity.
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
refine(eq_trans _ Px).
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ exact(sstore_frame_word x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow a Slots).
+ apply bool_decide_spec in Mask;subst f.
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
exact(Write site f args x body ls rt v z W L Here En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.

Theorem destruct_saved_words {F} main(start s t:state 64 F) ev rec lower:
startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->mapped start ->
frame_record ev ->w2n rec+104<=w2n ev ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall a,saved_destruct_word ev rec a ->memory z a=memory x a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall a,saved_destruct_word ev rec a ->memory t a=memory s a.
Proof.
intros St Site Fetch M Fr Gap Time Write Call a Watch.
destruct(saved_destruct_bounds ev rec a Fr Gap Watch)as(_ & _ & _ & Hand & Slots & Range).
refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec a St Site Fetch (path_mapped _ _ _ _ M Site) Fr Gap Hand _ Call)).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit;change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 St)).
rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s).
refine(destruct_clear_flow h y ev r lower a (path_mapped _ _ _ _ M Hit) Ev Fr Slots Range _ Eval Good End).
intros site f args x body ls rt v z W L Here En Body Bound.
exact(Write h site f args x body ls rt v z Hit Eq W L Here En Body Bound a Watch).
Qed.
End Qz24d9.

Module Qz24da.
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
Import Qz1c5b Qz1cfc Qz224d Qz2212 Qz24c3 Qz221f Qz24d1 Qz24c5 Qz24c9 Qz2216 Qz2276 Qz2249 Qz226b Qz2217 Qz181e Qz2244 Qz24d7 Qz24d3 Qz24d2 Qz24d5 Qz22eb Qz226a Qz182f Qz1f47 Qz24d9 Qz1f39 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz1 Qz1cea Qz450 Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz23 Qz1ebf Qz12bc Qz473 Qz18 Qz186f Qzdf7 Qz1374 Qz185e Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz3c3 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_high_witness input ctxt initial k main start (h o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
reached main start frame_dispatch_call o ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n ev<=w2n p ->scratchStart<=w2n p /\w2n ev<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
returning_witness_read_cell q x p.
Proof.
intros D boot Sys Hit U P Site Eq (N & ((Exec & Packet & Bank & Slot) & _) & _) Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(frame_dispatch_call,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(cut_dispatch_arenas boot o lower M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Sys Site) Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
destruct Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(nested_frame_geometry _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(destruct_witness_cell input ctxt initial k h p lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Theorem destruct_high_words input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p) ->
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(destruct_high_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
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
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.

Theorem destruct_body_credit input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
spendable t ev<=spendable h ev /\gas_cell t ev 32=gas_cell h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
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
End Qz24da.

Module Qz24db.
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
Import Qz76 Qz2b5 Qz318 Qz12c7 Qz1c23 Qz334 Qz319 Qz2db Qz18 Qz5be Qz7c1 Qz36e Qz81 Qz3ab Qzc54 Qz12c5 Qz5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import ListNotations.
Definition query_helpers:=ext_scratch_helpers++map strlit
["u256_is_zero";"acct_is_empty";"u256_lt";"u256_sub";"acct_copy";"u256_add";"htab_item";"htab_del";"jdel";"destroy_storage";"jset";"set_account";"destroy_account";"modify_state_commit"].
Definition query_calls:=Eval vm_compute in fold_left add_arena_routine query_helpers ext_scratch_seed.
Definition query_body_ok (p:prog 64):=
arena_check query_calls p &&
forallb(fun k=>call_global_check k (enabled(checked_keys k))p)
(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) &&
check_marks [] p &&writes_other_heap p &&excludes_site mem_init_mark after_memory_init p.

Lemma query_checks f : List.In f (map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
match FLOOKUP guest_table f with Some(_, (p,_))=>query_body_ok p |None=>false end=true.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.

Theorem query_globals {F}(x z:state 64 F) f args body ls rt v sp:
mapped x ->
List.In f (map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
scratch_value sp(globals x) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall low,allocated_through low(globals x) ->allocated_through low(globals z)).
Proof.
intros M Name (vs & A & L & _) Run Sp.
pose proof(query_checks f Name)as Check.
unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP guest_table f)as[[params [b sh]]|];[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold query_body_ok in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((((C & G) & H) & W) & E).
set(y:=set_locals ls(dec_clock x))in *.
split.
- intros key In.
destruct(in_app_or (map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) [strlit "scratch_ptr"] key In)as[I|[<-|[]]].
+ rewrite forallb_forall in G.
exact(full_globals_sound _ _(@checked_keys_sound F _)_ (G key I) y z _ (proj1 M) Run).
+ pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) query_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
transitivity(Some(ValWord sp));[exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ C y z _ M Sp Run Logic.I)|symmetry;exact Sp].
- intros low Init;exact(returning_marked_heap_floor _ y z low v (proj1 M) H W E Init Run).
Qed.
End Qz24db.

Module Qz24dc.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* The five handles read by lookup_indexes and child_access_rows.
   Keep the original height witness even when unrelated allocations
   move the heap cursor. *)
Definition read_peer (bs tx msg base:word 64) off:Prop:=
(base=bs /\off=72) \/ (base=tx /\ (off=8 \/off=40)) \/
(base=msg /\ (off=152 \/off=160)).

Definition read_peers {F}(s t:state 64 F)bs tx msg:Prop:=
forall base off,read_peer bs tx msg base off ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r.

Lemma read_peers_trans {F}(s u t:state 64 F)bs tx msg:
read_peers s u bs tx msg ->read_peers u t bs tx msg ->read_peers s t bs tx msg.
Proof.
intros A B b i P;destruct(A b i P)as(E & H);destruct(B b i P)as(D & G).
split;[now rewrite D|intros h r Slot R;apply G;[now rewrite E|exact(H h r Slot R)]].
Qed.

Lemma read_peers_same {F}(s t:state 64 F)bs tx msg:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->read_peers s t bs tx msg.
Proof.
intros E D B b i _;split;[unfold gas_cell;now rewrite E|].
intros h r _;exact(truncate_row_data s t h r E D B).
Qed.

Lemma read_peers_frame {F}(s t:state 64 F)bs tx msg:
state_frame t=state_frame s ->read_peers s t bs tx msg.
Proof.
intro E;apply read_peers_same;[exact(f_equal (@memory _ _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)].
Qed.

Lemma peer_location {F}(s:state 64 F)bs tx msg old fresh warm base off h r hp owns:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
read_peer bs tx msg base off ->gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
List.In r old \/ (List.In r fresh /\exists spec,List.In spec tx_rows /\record_offset spec=off /\base=tx) \/List.In r warm.
Proof.
intros B T W G P Slot Tr.
assert(Find:forall specs items spec,
List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->record_offset spec=off ->
(forall q,List.In q items ->List.In q((old++fresh)++warm)) ->List.In r items).
{ intros specs items spec Bind Member Off Inc.
destruct(row_binding_member _ _ _ _ spec Bind Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q items)by(rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Off,Slot in Read;injection Read as Same.
now rewrite(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 G q (Inc q I))) Same). }
destruct P as[(-> & ->)|[(-> & D)|(-> & D)]].
- left;apply(Find _ _ account_index_table B);[apply in_or_app;right;now left|reflexivity|].
intros;apply in_or_app;left;apply in_or_app;auto.
- right;left.
assert(Spec:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct D as[->| ->];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];split;[cbn;auto 10|reflexivity|cbn;auto 10|reflexivity]. }
destruct Spec as(spec & I & E);split;[|exists spec;auto].
apply(Find _ _ spec T I E);intros;apply in_or_app;left;apply in_or_app;auto.
- right;right;destruct D as[->| ->];
[apply(Find _ _ (Build_record_table 152 20 24 4) W)|apply(Find _ _ (Build_record_table 160 52 56 4) W)];
[cbn;auto|reflexivity|intros;apply in_or_app;auto|cbn;auto|reflexivity|intros;apply in_or_app;auto].
Qed.
End Qz24dc.

Module Qz24dd.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qzed2 Qze9a Qzefe Qze97 Qz670 Qzc08 Qz185a Qz6a5 Qzd60 Qz8c5.
Import Qz24dc Qzdef Qz9d Qz8f2 Qzc0c Qz6aa Qzebc Qzeed.
Import Qze6b Qz221a Qz1cfe Qz8b7 Qze68 Qzde Qz477 Qz18 Qze6a Qze93 Qz54 Qze99 Qz5 Qz1577 Qz159.
Import Qz1850 Qz1f10.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:= (fun s:state 64 F=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first).
Definition peers_effect(s t:state 64 F):=RM t /\read_peers s t bs tx msg.
Lemma peers_frame(s t:state 64 F):RM s ->state_frame t=state_frame s ->peers_effect s t.
Proof. intros R E;exact(conj(proj1(query_frame bs pl rows n bo arr tx log builder msg fence first s t R E))(read_peers_frame s t bs tx msg E)). Qed.
Lemma peers_trans(s u t:state 64 F):peers_effect s u ->peers_effect u t ->peers_effect s t.
Proof. intros(_ & A)(B & C);exact(conj B(read_peers_trans s u t bs tx msg A C)). Qed.

Lemma peers_heap_words(s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->peers_effect s t.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _) R
H D B Keep;split;[exact R|intros base off P].
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).

pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b size Group I Seg)as Low.
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Steps.

Import ListNotations.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@peers_effect F bs pl rows n bo arr tx log builder msg fence first).

Lemma peers_restore(o s t:state 64 F):
state_frame t=state_frame s ->E o s ->E o t.
Proof.
intros Frame A.
exact(peers_trans bs pl rows n bo arr tx log builder msg fence first o s t A
(peers_frame bs pl rows n bo arr tx log builder msg fence first s t (proj1 A) Frame)).
Qed.

Lemma peers_low(o s t:state 64 F):
E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k (map strlit ["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp & _ & _ & _ & H & Al & Max & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp (proj1 A) H
ltac:(unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H) Al (conj(N.le_refl _)Max)
(K (strlit "bs") ltac:(cbn;tauto)) (K (strlit "ts") ltac:(cbn;tauto)) D B Keep)as R.
refine(peers_trans bs pl rows n bo arr tx log builder msg fence first o s t A
(peers_heap_words bs pl rows n bo arr tx log builder msg fence first s t hp (proj1 A) R H D B _)).
intros a _;exact(Keep a).
Qed.

Lemma peers_operand(o s t:state 64 F):operand_heap s t ->E o s ->E o t.
Proof.
intros(G & D & B & W) A;refine(peers_low o s t A D B _ W);intros;now rewrite G.
Qed.

End Steps.
End Qz24dd.

Module Qz24de.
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
Import Qz1c5b Qz229a Qz2244 Qz24dd Qz22eb Qz225e Qz220e Qz24cc Qz3 Qz1 Qz44f Qz12bc Qz186f Qz5d5 Qz81 Qz55 Qze3 Qze99 Qze97 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem readable_getter_relocation input ctxt initial k (s t:S) key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot getter s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->has_word s(strlit "addr")key ->readable_key bs tx msg fence first s key ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
relocation_step s t bs tx msg fence first.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\relocation_step s u bs tx msg fence first).
refine(proj2(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj (proj1 I) (relocation_frame s s bs tx msg fence first eq_refl)) _ _ _ _ Call)).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(relocation_trans s u w _ _ _ _ _ Read (relocation_frame u w _ _ _ _ _ Frame))).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
exact(conj Post (relocation_trans s u w _ _ _ _ _ Read (relocation_heap u w _ _ _ _ _ hp next F))).
- intros en last rv At Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(lookup_indexes_data s en bs pl rows n bo arr tx log builder msg fence first I
(f_equal (@memory_globals _)Fr)(f_equal (@memaddrs 64 _)Fr)(f_equal (@be 64 _)Fr))as(_ & Cache & Ix).
assert(Step:relocation_step en last bs tx msg fence first).
{ destruct Key as[Key|Created].
+ assert(Mode:lookup_key en bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix)) Low)|now left]. }
destruct(key_facts_of_lookup en bs tx key Ix Mode)as(Tx & Bl).
exact(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L).
+ destruct(created_key_reads en bs tx msg fence first key
(created_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(relocation_frame s en bs tx msg fence first Fr X V)) Created)
Ix)as(Tx & Bl).
exact(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L). }
exact(conj (proj1(Step _ L)) (relocation_trans s en last _ _ _ _ _ Read Step)).
Qed.
End Qz24de.

Module Qz24df.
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
Import Qz1c5b Qz1cfc Qz221f Qz24d1 Qz24c5 Qz24c9 Qz2216 Qz24de Qz226b Qz2244 Qz24d2 Qz22eb Qz226a Qz226f Qz220e Qz2270 Qz182f Qz105f Qz3 Qz1 Qz1cea Qz450 Qz44f Qz1a9 Qz4a Qz23 Qz1ebf Qz12bc Qz18 Qz186f Qzdf7 Qz1374 Qz185e Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_record_witness input ctxt initial k main start (h o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
reached main start frame_dispatch_call o ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n rec<=w2n p ->scratchStart<=w2n p /\w2n rec<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
returning_witness_read_cell q x p.
Proof.
intros D boot Sys Hit U P Site Eq (N & ((Exec & Packet & Bank & Slot) & _) & _) Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(frame_dispatch_call,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(cut_dispatch_arenas boot o lower M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Sys Site) Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
pose proof Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(nested_frame_geometry _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(proj2(proj2 Exec))as R.
destruct R as(e & r & _ & R & _ & Lo & _).
pose proof(proj1(proj2(proj1 Exec)))as Cur;rewrite Cur in R;injection R as <-.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(destruct_witness_cell input ctxt initial k h p lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Definition destruct_queries:=List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"].
Theorem destruct_relocation input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_queries ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n rec<=w2n p ->memory z p=memory x p /\relocation_step x z bs tx msg fence first.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(destruct_record_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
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
split;[exact(Keep addr High)|].
exact(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl)
(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)).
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
split.
2:{ exact(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl)
(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty))). }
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
split.
2:{ exact(relocation_trans x c z _ _ _ _ _ (relocation_frame x c _ _ _ _ _ eq_refl)
(readable_getter_relocation input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v
D (reached_trans _ _ _ _ _ _ Visit Into) U P Tc eq_refl
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
Floor Call Bound)). }
exact(readable_getter_watch input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) Mx Tc key
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
eq_refl High Safe Call).
- destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj(Keep addr High Safe)(proj2 Cov)).
Qed.
End Qz24df.

Module Qz24e0.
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
Import Qz220e Qz1b08 Qzd4 Qz4a Qzde Qz1376 Qz1c23 Qz1b51 Qz1374 Qz2c Qz136f Qz3ab Qz1981 Qz1377 Qz5 Qz670 Qz189c Qz1375.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem relocation_invariant {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first (sp:word 64):
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
memaddrs z=memaddrs en ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals en)k) ->
(forall low,allocated_through low(globals en) ->allocated_through low(globals z)) ->
w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory z a=memory en a) ->
relocation_step en z bs tx msg fence first ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx & (owns & Rt & Res) & Ox) Dom Gk Grow SpRec High Step.
destruct(Step owns Rt)as(ROz & Keep).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory z a=memory en a)
by(intros b len a Ob Mb Cw;exact(Keep b len Ob Mb a Cw)).
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r /\pair_packet en p r).
{ intros p r[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair en ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,gas_cell en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite T in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & E);lia. }
destruct(packet_hp en ev rec tail Px)as(hp & Hp).
split.
- apply(xinv_high_update en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ exact Grow.
+ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved en ev rec hp a(full_pair en ev rec Act)Fe Hp A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists owns;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell en p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob & Mb);exact(conj Ob Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qz24e0.

Module Qz24e1.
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
Import Qz1cfc Qz24db Qz24df Qz22eb Qz24e0 Qz3 Qz44f Qz1a9 Qz1b51 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz5 Qz12ab Qz1010 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_query_rj input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_queries ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first x ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound J.
pose proof(destruct_relocation input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound)as Keep.
destruct(proj1(proj2(proj1(proj1 J))))as(base & cap & sp & _ & _ & Sp & Le & _).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Hit)(lreach_reached _ _ _ _ At))as Mx.
destruct(query_globals x z f args body ls rt v sp Mx Name En Call Sp)as(Keys & Grow).
exact(relocation_invariant x z o root stack ev rec tail l bs tx msg fence first rec
(proj1 Bo) J (proj1(evaluate_invariants _ _ _ _ Call)) Keys Grow (N.le_refl _)
(fun p H=>proj1(Keep p H))(proj2(Keep rec(N.le_refl _)))).
Qed.
End Qz24e1.

Module Qz24e2.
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
Import Qz1c5b Qz1cfc Qz224e Qz2258 Qz24cd Qz229a Qz221f Qz24d1 Qz24c9 Qz2250 Qz2249 Qz2247 Qz24cb Qz22eb Qz225e Qz226f Qz220e Qz2270 Qz182f Qz225b Qz105f Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz1ebf Qz12bc Qze0 Qz18 Qz186f Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz1377 Qze3 Qz5 Qz670 Qz12ab Qz1010 Qz1e Qz159 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem emit_relocation_step input ctxt initial k main start (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark emit_phrase x opcode h ->
relocation_step o x bs tx msg fence first.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(indexed_transfer_tables_same_data o h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
set(Pred:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u /\relocation_step o u bs tx msg fence first).
refine(proj2(before_destruct_emit h x ev J M (proj1(proj1(proj1(proj2(proj2 B))))) Fr
(conj Init (relocation_frame o h _ _ _ _ _ Eq)) _ _ _ At)).
- intros u z E (T & A);split.
* exact(indexed_transfer_tables_same_data u z _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)T).
* exact(relocation_trans o u z _ _ _ _ _ A (relocation_frame u z _ _ _ _ _ E)).
- intros u z Op _ (T & A);split;[exact(transfer_operand u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G & Dm & Byte & W).
pose proof(proj1 T)as(hp & _ & _ & _ & H & Al & Cap & _).
refine(relocation_trans o u z _ _ _ _ _ A (relocation_heap u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
* unfold heap_ptr_at;now rewrite G.
* split;[apply N.le_refl|exact Cap].
* intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.

intros site x f args body ls rt z v At Here Name En Call (Tables & Prev).
enough (Both:Pred z /\relocation_step x z bs tx msg fence first)
by exact(conj(proj1 Both)(relocation_trans o x z _ _ _ _ _ Prev (proj2 Both))).
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Into) R Call)). }
destruct Name as[<-|Name].
{ destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj T (proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
split;[exact(destruct_warm_transfer x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
* exact(alive_transfer_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Sep eq_refl
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
* pose proof(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _ (proj1 Ty) (proj1(proj2 Ty)) Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj1(proj2 Ty)) Mode)as(Tx & Bl).
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty)).
+ destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
split.
* exact(readable_getter_transfer input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D (reached_trans _ _ _ _ _ _ Visit Atx) Here U P Mx Tables Ax Key Floor En Call Bound).
* destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:transfer_step c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(covered_getter input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)
(getter_relocation input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(created_getter_transfer input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl
(created_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) K) Tc)). }
exact(relocation_trans x c z _ _ _ _ _ (relocation_frame x c _ _ _ _ _ eq_refl) (proj2 Cov)).
Qed.
End Qz24e2.

Module Qz24e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1953 Qz21fe Qz3ae Qz123d Qzd4 Qz3 Qz17c Qz1955 Qz1954 Qz318 Qz3e4 Qz4a Qzde Qz1376 Qz8b1 Qz18a0 Qz18 Qz1350 Qz136c Qz2ac Qz7c1 Qz1044 Qze1 Qz31e Qz81 Qz3ab Qz5 Qz1368 Qz1e Qz159 Qz4f.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

Theorem emitter_protected_packet input ctxt s0 k en t ev rec hp rv (P:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->full_packet en ev rec ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(ev+n2w 88)%w ->owned_merge_log en ev P ->
(forall a,owned_packet_cell en ev a ->P a \/scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
full_packet t ev rec /\forall a,P a ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Range P88 Layout Owned Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
split;[|intros;rewrite Mem;reflexivity].
apply(full_packet_frame en t ev rec Pk(mapped_addrs en t Me(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0077.Qz1955.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0077.Qz1955.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0077.Qz1955.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Here:calls_here ProofBatch0077.Qz1955.log_site(strlit "log_append")ProofBatch0077.Qz1955.log_args)by(split;reflexivity).
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).

assert(Px:owned_merge_log x ev P).
{ pose proof Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0077.Qz1955.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0077.Qz1955.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p)
by(intros p I;specialize(Range p I);lia).
destruct(append_scratch_protected (set_locals ls(dec_clock x)) z ev entry h v P Mx Fr Ptr
(proj2 Bound) Band P88 Px Name Log Ex)as(_ & K).
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
assert(Whole:forall a,P a ->memory t a=memory en a).
{ intros a A;destruct(Range a A)as[Lo|High].
- refine(emitter_older_word input ctxt s0 k en t ev hp rv a D M Enter Fr Ev H Hi Lo _ Run).
destruct Layout as(ld & data & n & cap & Slot & Vec & Low & Gap & Pos & Fit & End & Sep).
exists ld,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
intros p [->| ->];apply Sep;assumption.
- rewrite Mem,K by exact A;exact(Keep a High). }
split;[|exact Whole].
assert(Active:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;destruct(Owned a A)as[I|High];[|exact(Keep a High)].
pose proof(Whole a I)as W;rewrite Mem,K in W by exact I;exact W. }
pose proof(full_log_append(set_locals ls(dec_clock x)) z ev rec entry h v Active Mx Fr Ptr (proj2 Bound) Name Log Ex)as Pz.

apply(full_packet_frame z t ev rec Pz(mapped_addrs z t(mapped_preserved _ _ _ _ Ex Mx)(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
Qed.
End Qz24e3.

Module Qz24e4.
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
Import Base Classical.
Import Qz21fc Qz24e3 Qz1b08 Qzd4 Qz3 Qz2b5 Qz1369 Qz1899 Qz4a Qz1376 Qz1b51 Qz1b29 Qz1983 Qz18 Qz1374 Qz1350 Qz136c Qz2ac Qz81 Qz3ab Qz1981 Qz1377 Qzf0d Qz5 Qz1e Qz189c Qz159 Qz1375 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Theorem emitter_chain input ctxt s0 k s t o root stack ev rec tail l bs tx msg fence first rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)s ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
(forall hp owns,runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
append_slot_apart s s ev hp bs tx msg owns tail) ->
evaluate(function_body guestFn_emit_transfer_log,s)=(Some(panSem.Return rv),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros D start Map Enter N ((Sx & Px & Plx & L88) & (owns & Ren & Res) & Obs) Slots Run.
pose proof(path_mapped _ _ _ _ Map Enter)as M.
pose proof Ren as(cursor & _ & _ & _ & Hc & Ac & Lim & _).
pose proof(Slots cursor owns Ren Hc)as Apart.
pose proof Px as Pen.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act & Tl & Asep).
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
change(w2n heap_limit)with scratchStart in Lim.
pose proof(heap_frozen_below s cursor bs tx msg fence first owns ev rec tail Ren Hc Pen)as Below.
set(P:=append_keep s s ev rec tab cursor bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off & O & ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(deletion_log_band s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:owned_merge_log s ev P)by exact(append_big_owned s s ev rec tail cursor bs tx msg fence first owns tab Fe Rlo Ren Hc Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n heap_limit)in Lim.
assert(Owned:forall a,owned_packet_cell s ev a ->P a \/scratchStart<=w2n a).
{ intros a [(tb & T & Del)|(ld & L & i & I & ->)].
- rewrite P136 in T;injection T as <-;left;left;exact Del.
- destruct Own as(ld' & data & n & cap & Slot & Vec & Low & Gap' & _).
rewrite L in Slot;injection Slot as <-;right;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;lia);lia. }
destruct(emitter_protected_packet input ctxt s0 k s t ev rec cursor rv P D Map Enter Fe
(proj1(proj1 Sx)) Hc Lim Act Band P88 Hbig Owned Run)as(Final & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall name,List.In name append_kept_keys ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ assert(Ok:forallb(fun key=>call_global_check key (preserves_key key 12)(function_body guestFn_emit_transfer_log))append_kept_keys=true)
by(vm_compute;reflexivity).
rewrite forallb_forall in Ok;intros name I;exact(full_globals_sound _ _ (preserves_key_sound name 12) _ (Ok name I) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
destruct(transfer_log_frontier s t _ cursor rv (or_introl eq_refl) M Hc Ac Lim Run)as(stop & Hst & Ast & Lo1 & Hi1).
assert(Grow:forall low,allocated_through low(globals s) ->allocated_through low(globals t)).
{ intros low(h & Hh & L1 & U1);exists stop;split;[exact Hst|unfold heap_ptr_at in Hc;rewrite Hc in Hh;injection Hh as <-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,gas_cell s pp 136=panSem.Word tp ->
memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as <-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _ & Oq & _ & Rq & _).
rewrite T in Q136;injection Q136 as <-.
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roofq & _);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[split;[|split;[split;[|split]|split]]|].
- apply(executing_stack_keys s t ev rec Fe Gap);[intros key I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact Final.
- intros pp q I;apply(full_packet_frame s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
destruct(packet_hp s ev rec tail Px)as(hps & Hps).
pose proof(full_pair s pp q(Tl pp q I))as(tq0 & ok0 & on0 & oo0 & oc0 & sz0 & st0 & Q0 & _ & Oq0 & _ & Rq0 & _).
pose proof Oq0 as(Q01 & Q02 & Q03 & Q04 & Q05).
pose proof Hps as Hq;unfold heap_ptr_at in Hq,Hc;rewrite Hc in Hq;injection Hq as <-.
destruct(active_cell_shape_hp s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+ destruct(packet_heap_reserved s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A X)as(b & len & Rs & Cw).
apply Keep;right;right;left;right;exists pp,q,b,len;exact(conj I(conj Rs Cw)).
+ apply Kev;lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:gas_cell s ev 136=panSem.Word tb)by(unfold gas_cell in *;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i).
{ intros i I0;unfold gas_cell;apply Keep;left;right;right;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(clear_transfer s t tab sd a Hdr).
assert(T8:gas_cell s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136 & Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(relocated_back_five s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold gas_cell in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold gas_cell in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split.
+ refine(chain_from_entry s t cursor stop bs tx msg fence first ((ev,rec)::tail) owns Ren Res
(tail_full_push s ev rec tail Act Tl) Hc Hst Ast (conj Lo1 Hi1) _ _ Dom Be _ Kfive).
* apply Kg;cbn;tauto.
* apply Kg;cbn;tauto.
* intros a A;apply Keep;right;right;left;left;exact A.
+ intros a H;rewrite <-(Obs a H);destruct H as([A|A] & _);[apply Keep;right;left;exact A|apply Kev;lia].
Qed.
End Qz24e4.

Module Qz24e5.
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
Import Qz2207 Qz20b3 Qz220e Qz1f47 Qz4a Qz1b51 Qz1b29 Qz1374 Qz188c Qz1981 Qzf0d Qz5 Qz159 Qz1375.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma emitter_slots {F}(s x:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->packet_state s ev rec tail ->
rj_inv s ev rec tail l bs tx msg fence first x ->
reserved_log s bs tx msg fence first ev ->log_tail_apart s ev tail ->
relocation_step s x bs tx msg fence first ->log_header_frame s x ev ->
forall hp owns,runtime_tables_owning x bs tx msg fence first owns ->heap_ptr_at x hp ->
append_slot_apart x x ev hp bs tx msg owns tail.
Proof.
intros N (_ & Tl & _) ((_ & Px & _ & L) & _ & Obs) Res Apart Step (Pub & Words) hp owns Rt H.
assert(Rx:reserved_log x bs tx msg fence first ev).
{ intros q data cap Slot Data Cap Small Low.
rewrite Pub in Slot;rewrite (Words q Slot 0 ltac:(cbn;auto))in Data;rewrite (Words q Slot 16 ltac:(cbn;auto))in Cap.
destruct(Res q data cap Slot Data Cap Small Low)as(G & own & T & O).
exact(conj G(ex_intro _ own(conj(proj1(Step own T))O))). }
assert(Ax:log_tail_apart x ev tail).
{ intros q data cap Slot Data Cap Small Low p r base len I Seg.
rewrite Pub in Slot;rewrite (Words q Slot 0 ltac:(cbn;auto))in Data;rewrite (Words q Slot 16 ltac:(cbn;auto))in Cap.
apply(Apart q data cap Slot Data Cap Small Low p r base len I).
destruct(nested_records_above _ _ _ _ _ N p r I)as(High & Fr).
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(Tl p r I)as(tab & ok & on & oo & oc & size & stride & T & _ & (O1 & O2 & O3 & O4 & O5) & _ & B & _).
assert(Keep:forall a,w2n ev+280<=w2n a ->memory x a=memory s a).
{ intros a A;apply Obs;split;[now right|intro E;rewrite E in A;rewrite frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia]. }
refine(relocated_back_five s x p tab base len T _ _ Seg).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
pose proof Rt as(h & _ & _ & _ & Top & _ & Limit & _).
unfold heap_ptr_at in Top;pose proof H as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
destruct(reserved_frozen_log x ev rec tail l bs tx msg fence first hp owns Px L Rx Ax Rt H Limit)
as(d & n & c & _ & _ & (Data & _ & Cap) & Pos & _ & _ & _ & End & Clear).
pose proof(proj1 Px)as Act.
intros l0 data count cap Slot (D & _ & C) Fit Low.
rewrite L in Slot;injection Slot as <-.
rewrite Data in D;injection D as <-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64 /\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Cl).
destruct(proj2(Cl l d c L Data Cap (proj2 Small))Low (c-1)ltac:(lia))as((cursor & _ & Bound & Bounded) & _).
change(w2n cursor<=scratchStart)in Bounded;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.
End Qz24e5.

Module Qz24e6.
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
Import Qz1cfc Qz224d Qz2215 Qz2218 Qz224a Qz24bf Qz24c0 Qz24c1 Qz24da Qz2212 Qz24e1 Qz24df Qz2276 Qz2206 Qz2249 Qz24e2 Qz24e4 Qz24e5 Qz2217 Qz20b3 Qz24d3 Qz24d5 Qz22eb Qz220e Qz1f47 Qz24d9 Qz105f Qz2f2 Qzd4 Qz3 Qz2b5 Qz1c1f Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz127b Qz23 Qz319 Qz473 Qz1b51 Qze0 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz6f5 Qz1377 Qze3 Qz5 Qz670 Qz12ab Qz1010 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->state_frame h=state_frame s ->
caller_path emit_mark emit_phrase mid opcode h ->
forall b len,relocated_segment s ev b len ->forall p,contained_word b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
heap_in_range x /\deletion_prefix s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(before_deletion h x site args (fun u=>heap_in_range u /\deletion_prefix s u ev tx msg) Mh
_ _ _ At Here).
- intros u v Data Dom Be (Range & Pre).
split;[apply(same_heap_range u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(deletion_prefix_data s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _ (or_introl(or_introl eq_refl)))))as(top & _ & _ & _ & Hp & Al & Max & BT' & TF' & FM' & MF' & FH' & _).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _ (or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(deletion_cell_location s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' & len & Seg & Word)].
+ exact(proj2(proj2(Prefix p Watch))).
+ exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call (_ & Pre).
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv Trail Name))as Prefix.
pose proof(watch_header s u ev l Slot (fun p Watch=>proj2(proj2(Prefix p (or_introl Watch)))))as Header.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
exact(deletion_emit_call input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) Trail Name En Call Pre).
Qed.

Theorem indexed_destruct_body_buffer input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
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
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr") 22)opcode=true)by(vm_compute;reflexivity).
pose proof(full_globals_sound _ _(preserves_key_sound (strlit "frame_mem_ptr") 22)_ GL h t r (proj1(path_mapped _ _ _ _ M Hit)) Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off [24;32;40] ->gas_cell t ev off=gas_cell h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w off)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w off)%w ltac:(lia)). }
unfold placed_frame_buffer,load_table;unfold gas_cell in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.

Theorem indexed_destruct_chain_ready input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
Qz81.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(destruct_chain_dispatch main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site) N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(reached_return_time _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(indexed_destruct_body_buffer input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(destruct_chain_flow h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq (proj1(proj2 B))) Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(destruct_query_rj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[Qz24df.destruct_queries map In];auto) At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(deletion_site_rj s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.

Theorem indexed_destruct_chain_complete input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
log_tail_apart s ev tail ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(indexed_destruct_chain_ready input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(watch_header s x ev l (proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Hit)(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
exact(emitter_chain input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) N
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(emitter_slots s y root stack ev rec tail l bs tx msg fence first N (proj1(proj2 X))
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) Log Apart
(relocation_trans s x y _ _ _ _ _ Rel (relocation_frame x y _ _ _ _ _ eq_refl)) Header) Run).
Qed.
End Qz24e6.

Module Qz24e7.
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
Import Qz1cfc Qz224d Qz2215 Qz2218 Qz224a Qz24bf Qz24c0 Qz24c1 Qz24da Qz2212 Qz24e1 Qz24df Qz2276 Qz2206 Qz2249 Qz24e2 Qz24e4 Qz24e5 Qz2217 Qz20b3 Qz24d3 Qz24d5 Qz22eb Qz220e Qz1f47 Qz24d9 Qz105f Qz2f2 Qzd4 Qz3 Qz2b5 Qz1c1f Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz127b Qz23 Qz319 Qz473 Qz1b51 Qze0 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz6f5 Qz1377 Qze3 Qz5 Qz670 Qz12ab Qz1010 Qz1e.
Import SourceSemantics.
Import Qz24e6 Qz1aac Qz1be2 Qz1bef Qz189e Qz23 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition destruct_fields (s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s /\
readable_target bs tx msg fence first s ev /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reserved_log s bs tx msg fence first ev /\log_tail_apart s ev tail.

Theorem light_destruct_dispatch input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart) Pb.
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct(indexed_destruct_chain_complete input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms (reached_root _ _) Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X & _) & _ & Obs) & Bt).
exact(conj(conj X Obs)Bt).
Qed.
End Qz24e7.

Module Qz24e8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qzf94 Qz318 Qz18 Qz2071 Qz31e Qz81 Qz1cc Qz5 Qzf73 Qz2072 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qz2ac Qz1 Qzf97 ReachKey Qzf8a Qz872 Qzf6f Qzf8c Qz206f Qz1f22 Qz55 Qz54 Qzde Qz4f Qze3 Qze1.
End Qz24e8.

Module Qz24e9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz55 Qz24e8 Qz1c63 Qz235b.
Lemma delegated_gate_word (g x:S) val ev:
mapped g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g delegated_warm x ->exists key,has_word x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold delegation_gate in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_ & Run).

destruct(returning_local_call g x None _ _ Run)as(b & ls & sh & ret & u & _ & _ & _ & Loc).
exists key;unfold has_word;rewrite Loc;exact Word.
Qed.

Lemma delegated_binding_word op (mid x:S) val ev:
(op=244 \/op=250) ->mapped mid ->priced_address mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(lookup_tail op)) mid delegated_warm x ->exists key,has_word x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(delegated_gate_word g x val ev M (priced_address_data mid g ev val eq_refl Placed) Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply bind_same.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>pose proof(mapped_preserved _ _ _ _ Run (M:mapped g))as Mu end.
destruct(only_binding _ _ _ _ (proj1(proj2(binding_checks op Op))) Mu R eq_refl)as(Bad & _).
destruct Op as[->| ->];discriminate Bad.
Qed.
End Qz24e9.

Module Qz24ea.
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
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.
Local Abbreviation gc:=(function_body guestFn_get_code).

Lemma code_read_frame_keys {F}(x z:state 64 F) r:panSem.code x=guest_table ->evaluate(gc,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(full_globals_sound k _(preserves_key_sound k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.





Theorem code_read_light {F}(s t o:state 64 F) ev rec ret bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(gc,s)=(Some(panSem.Return ret),t) ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap (Banks & Buffer).
destruct(executing_scratch_ptr s ev rec (proj1 Banks))as(sp & _ & L & H).
refine(high_keys_banks o s t ev rec Fe Gap(code_read_frame_keys s t _ (proj1 M) Run) _ Banks Buffer).
intros a A;apply(runtime_get_code_high s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.

Lemma gc_safe:directly_safe gc.
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma gc_complete:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End Qz24ea.

Module Qz24eb.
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
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz12bc Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.


Import Qz2221 Qz128a Qz12b7 Qz55.
Lemma lookup_indexes_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(lookup_indexes_data x y _ _ _ _ _ _ _ _ _ _ _ _ H (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)).
Qed.

Theorem local_ext_indexes input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
lookup_indexes ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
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

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(lookup_indexes_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as (Rm & Cache & Idx).
pose proof(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia) Sponge Rm Cache Idx Order eq_refl
(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl) Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(lookup_indexes_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(lookup_indexes_frame last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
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
pose proof(lookup_indexes_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as (RM2 & C2 & I2).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

destruct(runtime_get_code_tables en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz & Cz).
pose proof(runtime_get_code_read_indexes en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(lookup_indexes_frame last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
apply(lookup_indexes_frame u2 last2 _ _ _ _ _ _ _ _ _ _ _ _ (direct_return_frame _ _ _ _ Tail2)).
exact(lookup_indexes_frame z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Rz(conj Cz Iz))).
Qed.
End Qz24eb.

Module Qz24ec.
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
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz12bc Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.

Import Qzd4 Qz4a.
Theorem light_ext_code_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef /\gas_cell ef ev 112=gas_cell ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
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
pose proof(qbb_frame o ex en ev rec eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(exact(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(get_account_light input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(qbb_frame o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:gas_cell z ev 112=gas_cell ex ev 112).
{ exact(get_account_high_k input ctxt s0 k en z v1 (ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In) RMen target Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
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
pose proof(qbb_frame o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(code_read_light en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)
Me2 Sk Body2 Fe Gap Ien2)as Iz2.

lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
split.
2:{ unfold gas_cell;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2),
(f_equal memory (direct_return_frame _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order) Me2 Sk Body2 (ev+n2w 112)%w ltac:(change(w2n heap_limit)with scratchStart;lia))Ptr). }
apply(qbb_frame o last1 ef ev rec Ft1).
apply(qbb_frame o last2 last1 ev rec Ft2).
exact(qbb_frame o u2 last2 ev rec(direct_return_frame _ _ _ _ Tail2)(qbb_frame o z2 u2 ev rec eq_refl Iz2)).
Qed.

Theorem light_ext_code input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(light_ext_code_target input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End Qz24ec.

Module Qz24ed.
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
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz12bc Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.


Import Qz24ec Qz223e Qz1bee Qzddd Qz159 Qzf90 Qze05 Qz48e Qz473 Qz55.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Lemma ec_safe:directly_safe ec.
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma ec_complete:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma price_error_free {F}:@avoids_evm_error F cost_program.
Proof.
apply(evm_error_free_sound dispatch_nonfee (@no_dispatch_nonfee_error F)).
vm_compute;reflexivity.
Qed.

Lemma fresh_light {F}(x y o:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap (hp & stop & HF & G & Hi) (Banks & Buffer & fp0 & fp & sp & (Hp & Fp & Sp) & L & H & A & B & C & Al & Af & As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold heap_ptr_at in Hb;rewrite Hp in Hb;injection Hb as <-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(executing_scratch_ptr x ev rec(proj1 Banks))as(ptr & _ & Lo & Hr).
destruct(high_keys_banks o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W & Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite (G(strlit "frame_mem_ptr")) by discriminate 1;rewrite (G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n heap_limit)with scratchStart in Span.
unfold ordered_arenas;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.

Import Qzd4 Qz4a.
Theorem light_price_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(cost_program)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
rjbL o ev rec ef /\gas_cell ef ev 112=gas_cell ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y /\gas_cell y ev 112=gas_cell ex ev 112).
refine(price_suffix ex ef v Q Mx Run _ (fun x X=>proj2(proj2(proj1 X))) _ _).
- intros x y E _ _ (H & Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold gas_cell;rewrite(f_equal (@fst _ _) E:memory y=memory x);exact Slot.
- intros x y Fresh (H & Slot);split;[exact(fresh_light x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_ & _ & _ & _ & Hi).
rewrite <-Slot;unfold gas_cell;apply Hi.
pose proof Fe as(Base & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code_target input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W & Buf) & Slot).
split;[|exact Slot].
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qz24ed.

Module Qz24ee.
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
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz12bc Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.


Import Qz24ec Qz223e Qz1bee Qzddd Qz159 Qzf90 Qze05 Qz48e Qz473 Qz55.

Import Qz24ed Qz479 Qz1a9 Qzfc Qz31e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Definition code_read_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\
read_indexes en bs tx /\has_word en(strlit "addr")target /\lookup_key en bs tx target.

Import Qzd4.
Definition launch_target (o:S) ev rec(x:S):=rjbL o ev rec x /\gas_cell x ev 112=gas_cell o ev 112.
Lemma light_read_anch_target input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz81.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\gas_cell z ev 112=gas_cell x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_ext_code_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body)as((Bz & Pz) & Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I Lz(proj2(proj2 Ien))))).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_price_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q & Slot).
exact(conj Q Slot).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.

Lemma light_read_anch input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz81.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(light_read_anch_target input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End Qz24ee.

Module Qz24ef.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics.
Import extra.

Lemma local_price_indexes input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start cost_program s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let P:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
P s ->storage_key_order bs tx ->has_word s(strlit "addr")addr ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->P t /\priced_lookup_key t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(priced_lookup_indexes s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in * end.
assert(Reach:reached cost_program s(function_body guestFn_ext_code_of)u).
{ change cost_program with (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(local_ext_indexes input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D
(reached_trans _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor
(lookup_indexes_data s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End Qz24ef.

Module Qz24f0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics.
Import extra.


Import Qze97 Qz24ee Qz24ef.

Definition fixed_read_seed (en:S)bs pl rows n bo arr tx log builder msg fence first:=
exists key,w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first /\
has_word en(strlit "addr")key /\lookup_key en bs tx key.

Lemma forget_read_seed en bs pl rows n bo arr tx log builder msg fence first:
fixed_read_seed en bs pl rows n bo arr tx log builder msg fence first ->code_read_seed en.
Proof.
intros(key & Low & Order & (R & _ & I) & Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.

Lemma fixed_read_seed_var (x:S) bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
Qz81.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key (vs & Args & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _ (conj eq_refl _)))).
- lazymatch goal with |-lookup_indexes ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) end.
- lazymatch goal with |-lookup_key ?en _ _ _ =>exact(lookup_key_data x en _ _ _ Key eq_refl eq_refl eq_refl) end.
Qed.




Definition ext_marker(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(excluded_entry ext_marker price_leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site ext_marker price_leaf_safe delegation_gate=true.
Proof. vm_compute;reflexivity. Qed.

Lemma fixed_light_after_price op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=244 \/op=250) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(lookup_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same. }
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ ext_closed _ _ _ _ (proj1(M:mapped g)) gate_no_ext R)as No.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate (M:mapped g))as Mu.
destruct(only_binding _ _ _ _ (proj1(proj2(binding_checks op Op))) Mu R Mark)as(-> & ->).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(lookup_indexes_data mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl)(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
rewrite(handler_code_binding op Op)in Here;destruct Here as(_ & <-).
refine(fixed_read_seed_var u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.
End Qz24f0.

Module Qz24f1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz1f22 Qz31b.
End Qz24f1.

Module Qz24f2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz1f22 Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition wrong_price op(q:prog 64):=match q with
|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost")
|panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args)
|_=>false end.
Example price_shapes op:(op=244 \/op=250) ->
forallb(excluded_entry(wrong_price op)outside_price)(functions guestAst)=true /\
excludes_site(wrong_price op)outside_price(started_prefix(function_body(launch_fn op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End Qz24f2.

Module Qz24f3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz1f22 Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.

Lemma handler_setup_writer f:member_name setup_writers f=true ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->
f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply member_name_in in M;cbn[setup_writers map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.

Definition handler_lookup_layout (a:S)bs pl rows n bo arr tx log builder msg fence first:=
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\lookup_handles a bs pl rows n bo arr tx log builder msg fence first.
End Qz24f3.

Module Qz24f4.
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
Import Qz1cfc Qz21de Qz224d Qz2266 Qz2207 Qz2206 Qz2217 Qz24d4 Qz24d3 Qz24d5 Qz22eb Qz1f47 Qzd4 Qz3 Qz44f Qz1a9 Qz1376 Qz8b1 Qz24e6 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_destruct_recipient input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(readable_destruct_after_move input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal (@globals 64 _)Eq).
assert(Eh:active_child h ev)by(unfold active_child;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _ (or_introl eq_refl)) hp Ptr)as(top & _ & _ & Words).
pose proof(emit_layout_coverage s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:heap_ptr_at h hp)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(destruct_emit_call input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post & Keep).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(_ & Cov & Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(Post & Keep & _).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
Qed.
End Qz24f4.

Module Qz24f5.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzf0c Qzc0c Qz6f5 Qze97 Qzf0d Qzc08 Qz6a5 Qz159 Qz11aa.
Open Scope N_scope.

Lemma receipt_warm_rows {F}(s:state 64 F) ev old msg left right:
child_message_links s ev old ->child_message_links s ev msg ->
List.Forall2(represents_block_row s old)message_access_rows left ->
List.Forall2(represents_block_row s msg)message_access_rows right ->
List.Forall2(represents_block_row s msg)message_access_rows left.
Proof.
intros(A & B)(C & D) X Y.
assert(E:forall spec,List.In spec message_access_rows ->
load_table(memory s)old(record_offset spec)=load_table(memory s)msg(record_offset spec)).
{ intros spec [<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P & Width & Stride).
pose proof(proj1 K)as V.
assert(Same:table_address item=table_address other).
{ rewrite <-(slot_load _ _ _ _ P),<-(slot_load _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.

Lemma receipt_owns_rebase {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first old f low owns:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev old ->child_message_links s ev msg ->
runtime_tables_owning s bs tx old f low owns ->runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(hp & _ & _ & warm & Ptr & _ & _ & _ & Lower & Middle & Upper & End & _ & _ & _ & _ & W & _)
Old New (h & os & fs & ws & H & A & Max & Fit & _ & _ & _ & _ & Bs & Ts & O & R & V & Rest).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(receipt_warm_rows s ev old msg ws warm Old New V W).
Qed.
End Qz24f5.

Module Qz24f6.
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
Import Qz22eb Qzf0c Qzd4 Qz189f Qz1a9 Qz23 Qz24e7 Qz24f3 Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz24f4 Qz24f5 Qz1377 Qz5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition destruct_floors {F}(s:state 64 F) ev (msg:word 64):=
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,relocated_segment s ev b len ->w2n msg+176<=w2n b).

Theorem destruct_root_recipient input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->destruct_floors s ev msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(root & stack & tail & l & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(Nest & (X & (owns & R & Own) & Obs) & (Startup & _ & Access & Old) & _) &
_ & (R0 & Reads & Fields & Linked) & _ & Res & _) (LogFloor & PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(receipt_owns_rebase s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
(* This observation concerns the active recipient only. Forget the
    suspended packets before applying the existing dispatch theorem. *)
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Active:xinv ev rec [] l s).
{ destruct X as(Stack & (Packet & _) & Bank & Header).
refine(conj Stack(conj (conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(indexed_destruct_recipient input ctxt s0 k frame_dispatch_call s s t rec [] ev rec [] l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P (path_mapped _ _ _ _ M Site) (reached_root _ _) Fetch _ Target Order Floor
ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked))) Journal _ Run).
- refine(conj (single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links))) Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as <- <-|inversion Bad].
exact(conj(proj1(Own ev rec (or_introl eq_refl) base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_ & other & Ro & Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End Qz24f6.

Module Qz24f7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qz31e Qz8f2 Qz450 Qz23 Qze97 Qz4f Qz12ab Qzdf7 Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3 Qz2ac Qze3.
Import Qz16e2 Qz54 Qz55.
Import Qz2254 Qz2431 Qz22eb Qz152b Qz1aad Qz1eb6 Qz1 Qz1a9 Qz6ac Qzd54 Qz17c Qzd52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_table_bounds input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d body en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & Q & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
destruct(tail_transaction_floor input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(initialized_tail_journal start st M (Qz450.declaration_base _ _ _ D) Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Later)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(block_key_above_record bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.

Theorem indexed_commit_high input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros D start Site Path (R & Ix & Fields & Links) J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:separated_account_commit_key tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New & Index & Floor & All & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(creation_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New & Index & Floor & All & _ & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End Qz24f7.

Module Qz24f8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225f Qz229a Qz225b Qz3 Qz24f7 Qz1a9 Qz18 Qz81 Qz1eb4 Qz5 Qz670 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem child_indexed_destroy input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_destroy_storage)en ->
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
evaluate(function_body guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
created_key t bs tx msg fence first ca /\transfer_step en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M (R & Ix & Order & Links) Key J Run.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(SK & K & Before & After & Cap).
pose proof(covered_destroy_storage en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T & I & F & A & High & Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(created_key_keep en t bs tx msg fence first ca (fun owns H=>proj1(proj2 Step owns H)) Key).
Qed.
End Qz24f8.

Module Qz24f9.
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
Import Qz1c5b Qz8c3 Qz2ef Qz1c6 Qz3 Qz1 Qze05 Qz1a9 Qzde Qz1c5a Qz1c59 Qz1c23 Qzfc Qz23 Qz1c2d Qz206d Qz1bef Qz1c2b Qz1bee Qz1f22 Qz18 Qz186f Qz2c Qz12bf Qze1c Qze7 Qz2ac Qz5d5 Qze1 Qz31e Qze3e Qz81 Qz479 Qzf19 Qz54 Qz679 Qz906 Qz203d Qze3 Qze97 Qz5 Qz1cf9 Qzab5 Qzf79 Qz1e Qz6a5 Qz173 Qz1288 Qz12be.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

(* A resident address can sit between an old header and a relocated array.
   Keep the same separation witness through both marks. *)
Definition readable_phase {F} initial (s:state 64 F) tx key:=
account_key_phase initial s tx key \/ table_resident_key_at s tx 8 20 key.

Lemma readable_frame {F} phase(s t:state 64 F)tx key:state_frame t=state_frame s ->
readable_phase phase s tx key ->readable_phase phase t tx key.
Proof.
intros E[A|B];[left;exact(account_key_phase_frame phase s t tx key E A)|right;exact(table_resident_key_frame s t tx 8 20 key E B)].
Qed.
Theorem readable_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->readable_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->readable_phase false t tx key).
Proof.
intros R Tables [Old|Res] M K Run.
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Old M K Run)as(Rt & Next).
split;[exact Rt|intro E;left;exact(Next E)].
- destruct(returning_transaction_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" 20 key (or_introl eq_refl) ltac:(cbn;lia) M Tables Res K Run)as(Rt & Next).
split;[exact Rt|intro E;right;exact Next].
Qed.

Theorem readable_optional_high input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->readable_phase true en tx target ->
has_word en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_account_optional)) en result rv eq_refl Run)as(after & Mark & Tail).
pose proof(readable_mark_step true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_high en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark addr Floor)as H1.
pose proof(transaction_read_mark_layout en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(AtTail:reached(function_body guestFn_get_account_optional)en (after_account_mark(function_body guestFn_get_account_optional)) after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(optional_mark_branches _ _ after result target rv AtTail (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(readable_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm (readable_frame false after m tx target Fm (Next eq_refl)) M2 K2 Write)as(Rz & _).
pose proof(transaction_read_mark_high m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write addr Floor)as H2.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(block_lookup_high_ga input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.

Theorem readable_account_high input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true s tx key ->has_word s(strlit "addr")key ->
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
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:has_word en(strlit "addr")key)by(unfold has_word,en;cbn[set_locals locals];exact Lm).
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(readable_optional_high input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.

Theorem readable_account_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(readable_account_high input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia) ltac:(lia) U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(high_keys_banks o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Definition readable_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\readable_phase true en tx key /\has_word en(strlit "addr")key.

(* get_account invocations keep banks and buffer, given at each actual invocation: the entry reached from start,
   the actual clock cutoff at its end, and the runtime seeds; EvmErr is impossible (dispatch_nonfee). *)
Lemma readable_inv_light input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->Qz81.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached Qz1e.entry_call start(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z /\
readable_rt(set_locals ls(dec_clock x))) ->
preserves_invocation root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(readable_account_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.

Lemma readable_inv_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz81.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->Qz81.entry_call x'(strlit "get_account")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached Qz1e.entry_call start(function_body guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\readable_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(cut_invocation_anchor a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(readable_inv_light input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)ga_safe ga_complete Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End Qz24f9.

Module Qz24fa.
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
Import Qz1ebf Qz22eb Qz2434 Qz2424 Qz23b0 Qz2ac Qzddd Qz54 Qz18 Qz24f7 Qz2437 Qz1a9 Qzd54 Qz24f9.
Import Qzd5d Qzd65 Qzef0 Qzd60 Qzed2 Qz1293 Qzc08 Qz8c5 Qz6aa Qz6a5 Qz184 Qzc0c Qzebc.
Import Qze97 Qz1299 Qz129a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem indexed_getter_separated input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot getter s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->separated_block_account_key bs ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
refine(returning_account_frame_k input ctxt initial k getter s s t ret Tables D Site
(reached_root _ _) I _ _ _ _ Call).
- intros u w Frame L.
exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Indexes & Ord & Links) F.
exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F).
- intros en last rv At Fr Ad L Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(returning_initialized_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D (reached_trans _ _ _ _ _ _ Site At) U P ltac:(lia) L Floor (Ad ca Addr) Key Opt).
Qed.

Lemma indexed_low_read {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->w2n key+27<=w2n bs+80 ->heap_account_read true s tx key.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
Qed.

Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem indexed_nonce_high input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Sp Floor Call Time.
assert(Phase:readable_phase true s tx ca).
{ pose proof(proj1(proj2 I))as Reads.
destruct(readable_key_reads bs tx msg fence first s ca K Reads)as[[Low|High]|[Res _]].
- left;right;exact(indexed_low_read s bs pl rows n bo arr tx log builder msg fence first ca (proj1 I)Reads Low).
- left;left;exact(conj(proj1 Reads)High).
- right;exact Res. }
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct K as[Sep|Created].
- exact(conj(indexed_getter_separated input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))(or_introl Sep)).
- pose proof(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created)as Kg.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Kg Floor Get ltac:(lia))as(New & Keep & _).
exact(conj New(or_intror(created_key_keep g z _ _ _ _ _ _ Keep Kg))). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(indexed_commit_high input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final & High).
split;[exact(indexed_transfer_tables_same_data last t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals End)(f_equal memaddrs End)(f_equal be End)Final)|].
intros a H Fit.
rewrite(f_equal memory End:memory t=memory last),High by exact H.
rewrite(fresh_high _ _ _ _ Fresh a H),<-(f_equal memory E:memory g=memory s).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
exact(readable_account_high input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Visit)
(proj1(indexed_transfer_tables_same_data s g _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)) ca (readable_frame true s g tx ca E Phase) Arg
ltac:(rewrite(f_equal globals E:globals g=globals s);exact Sp) Fit H U P Get ltac:(lia)).
Qed.
End Qz24fa.

Module Qz24fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz4f5 Qzd4 Qz3 Qz1e6a Qz1ea6 Qz1eca Qz1 Qz16a Qzd52 Qz18 Qz9d Qz2ac Qz54 Qz55 Qze1 Qz81 Qz64f Qze97 Qze3 Qz5 Qz8f2 Qz6ac Qz173 Qz1ecb Qz4f.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation set_account := (function_body guestFn_set_account).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Import SourceSemantics.
Import Qz1ecc Qz1d56 Qzd54 Qz17c Qz6ad Qz1e50 Qz450 Qz1e Qz23.
Local Opaque evaluate guestAst guest_table.

Definition nonce_layout {F}(en:state 64 F)(R:state 64 F->Prop)log:Prop:=
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
(forall u,reached commit en journal_set u ->R u) /\
(forall u,reached commit en clear_storage u ->
R u /\(forall z,reached clear_storage u table_set z ->R z) /\
(forall z,reached clear_storage u journal_del z ->R z)).

Example commit_journal_stable:keeps_key(strlit "journal")after_init_name commit=true.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_layout_ready input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start commit en ->
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
nonce_layout en R log ->commit_layout_sites en R bs log.
Proof.
intros D start M Visit R (J & Writes & Clear).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->journal_binding u log).
{ intros body u Kind At.
destruct(reached_journal_entry_layout start u body M (Qz450.declaration_base _ _ _ D)
Kind(reached_trans _ _ _ _ _ _ Visit At))as(hp & buf & _ & _ & _ & _ & Cap).
split;[|exact Cap].
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Ce commit_journal_stable At));exact J. }
split.
- intros u At;exact(conj(Writes u At)(Binding _ _ (or_introl eq_refl)At)).
- intros u At;destruct(Clear u At)as(Ru & Setters & Deletes).
refine(conj Ru(conj Setters(conj _ _))).
+ intros z Key.
destruct Ru as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BG & _).
exact(initialized_destroy_key input ctxt s0 k u bs D(reached_trans _ _ _ _ _ _ Visit At)BG _ z Key).
+ intros z Del;exact(conj(Deletes z Del)(Binding _ _ (or_intror eq_refl)(reached_trans _ _ _ _ _ _ At Del))).
Qed.
End Qz24fb.

Module Qz24fc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e50 Qz1d56 Qzcca Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz31e Qz8f2 Qz6ac Qz3ac Qz333 Qz1aaa Qz1aab Qzd52 Qzd54 Qz450 Qz23 Qze97 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz24fb Qz1e51 Qz10d5 Qz1ecc Qz1e6a Qz1e6b Qz2ac Qz55 Qz54.
Local Opaque guest_table guestAst.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_set := (function_body guestFn_jset).

Example write_after_init:
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark
ProofBatch0085.Qz1d56.before_journal_name journal_set=false.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_writer_bounds input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start commit en ->
(body=journal_set \/body=clear_storage) ->reached commit en body u ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J (hp & old & fresh & warm & _ & _ & Limit & Positive & TF & FM & MF & End & B & T & _).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark
ProofBatch0085.Qz1d56.before_journal_name body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad (reached_trans _ _ _ _ _ _ Root Visit))as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(tail_transaction_floor input ctxt s0 k st _ u bs tx D Init Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & _).
pose proof(reached_keeps_key _ _ JK _ _ _ _ (path_code _ _ C _ _ Init) Stable Path)as FromInit.
pose proof(reached_keeps_key _ _ JK _ _ _ _ (path_code _ _ C _ _ Root) commit_journal_stable Visit)as FromCommit.
rewrite <-(proj2 FromCommit),(proj2 FromInit),Name in J;injection J as <-.
pose proof(block_key_above_record bs ltac:(lia));lia.
Qed.

Theorem nonce_commit_high input ctxt s0 k en t bs pl rows n bo arr tx log builder msg fence first ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start commit en ->
nonce_layout en (fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first)log ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros D start M Visit L High Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
destruct(nonce_layout_ready input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D M Visit L)as(Journal & Clear).
refine(observed_commit_return en t (fun st=>memory st a=memory en a) ret Map Run _ _ _ eq_refl).
- intros u v Frame Old;exact(eq_trans(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)Frame)Old).
- intros u v _ Same _ _ Old;rewrite(f_equal fst Same:memory v=memory u);exact Old.
- intros body u v val Kind At Eval Old;rewrite <-Old.
assert(Tables:runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
{ destruct Kind as[->| ->];[exact(proj1(Journal u At))|exact(proj1(Clear u At))]. }
destruct(nonce_writer_bounds input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first D Visit Kind At(proj1 L)Tables)as(Before & After & Buffer).
destruct Kind as[->| ->].
+ destruct(Journal u At)as(_ & Log & Cap).
exact(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first val a Map Tables Before After Log Cap At Eval High).
+ exact(returning_clear_storage_keeps_high_cell u v bs pl rows n bo arr tx log builder msg fence first val a (path_mapped _ _ _ _ Map At)(Clear u At)Before After Buffer High Eval).
Qed.
End Qz24fc.

Module Qz24fd.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18 Qz1e Qz455 Qz602 Qz332 Qz31b Qz2db Qz2f2 Qz197 Qz63 Qz454 Qz318 Qze3 Qz81 Qze1 Qz31e Qz453 Qz44a Qz44d Qz450 Qz23 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12a6 Qz3.
Definition nonce_observer(p:prog 64):=match p with
|DecCall k One f [Var Local addr] _ =>
bool_decide(k=strlit "a") && bool_decide(f=strlit "get_account") && bool_decide(addr=strlit "addr")
|_=>false end.
Example nonce_heap_checks:
forallb(excluded_entry nonce_observer Qz332.writer_family)(functions guestAst)=true /\
forallb(excluded_entry nonce_observer init_only)(functions guestAst)=true /\
excludes_site nonce_observer init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_nonce_heap {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(function_body guestFn_increment_nonce)s ->
heap_in_range s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers & Init & First).
exact(source_heap_region start s nonce_observer (function_body guestFn_increment_nonce) M
Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End Qz24fd.

Module Qz24fe.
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
Import Qz76 Qz3 Qz2b5 Qz12c7 Qz334 Qz18 Qz36e Qz12c5 Qz5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* is_account_alive keeps ev, cur_cont, evm_empty and frame_mem_ptr. *)
Example is_account_alive_frame_globals:
call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_is_account_alive)=true /\
call_global_check(strlit "cur_cont")(enabled(checked_keys(strlit "cur_cont")))(function_body guestFn_is_account_alive)=true /\
call_global_check(strlit "evm_empty")(enabled(checked_keys(strlit "evm_empty")))(function_body guestFn_is_account_alive)=true /\
call_global_check(strlit "frame_mem_ptr")(enabled(checked_keys(strlit "frame_mem_ptr")))(function_body guestFn_is_account_alive)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_optional_scratch_check:arena_check ext_scratch_calls(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem get_account_optional_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) ext_scratch_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ get_account_optional_scratch_check s t _ M Sp Run Logic.I).
Qed.

Theorem is_account_alive_frame_keys {F}(s t:state 64 F) r:
code s=guest_table ->evaluate(function_body guestFn_is_account_alive,s)=(r,t) ->
forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct is_account_alive_frame_globals as(G1 & G2 & G3 & G4).
destruct K as[->|[->|[->| ->]]].
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G1 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G2 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G3 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G4 s t r C Run).
Qed.
End Qz24fe.

Module Qz24ff.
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
Import Qz24fe Qz458 Qz4f5 Qz3 Qz32d Qz2df Qz1 Qze05 Qz1a9 Qzde Qz1c59 Qz1c23 Qz456 Qzfc Qz23 Qz1c2d Qz206d Qz1bef Qz1c2b Qz1bee Qz1f22 Qz18 Qz186f Qz2c Qz2ac Qz5d5 Qz31e Qz81 Qz479 Qze3 Qz128a Qze97 Qz5 Qz1c57 Qz1cf9 Qz1e Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem is_account_alive_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(runtime_tables_data en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite (f_equal fst Data:memory last=memory u).
exact(optional_high_ga input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ At0 At) Rx Phase eq_refl Sp ltac:(lia) ltac:(lia) U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_introl eq_refl)).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_introl eq_refl))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(qbb_data o last _ ev rec eq_refl (high_keys_banks o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.

Lemma alive_safe:directly_safe(function_body guestFn_is_account_alive).
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma alive_complete:complete_pairs(function_body guestFn_is_account_alive)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma is_account_alive_inv_light input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt r z,reached root start' site x ->Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z /\
ga_rt(set_locals ls(dec_clock x))) ->
preserves_invocation root start'(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(is_account_alive_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma alive_inv_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->Qz81.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(cut_invocation_anchor a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(is_account_alive_inv_light input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)alive_safe alive_complete Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End Qz24ff.
