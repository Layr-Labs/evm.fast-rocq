From Candidate Require Import ProofBatch0070 ProofBatch0069 ProofBatch0053 ProofBatch0000 ProofBatch0052 ProofBatch0014 ProofBatch0061 ProofBatch0046 ProofBatch0018 ProofBatch0001 ProofBatch0023 ProofBatch0005 ProofBatch0015 ProofBatch0034 ProofBatch0042 ProofBatch0047 ProofBatch0009 ProofBatch0065 ProofBatch0056 ProofBatch0067 ProofBatch0057 ProofBatch0051 ProofBatch0068 ProofBatch0044 ProofBatch0043 ProofBatch0013 ProofBatch0030 ProofBatch0004 ProofBatch0055 ProofBatch0110 ProofBatch0035 ProofBatch0033 ProofBatch0054 ProofBatch0066 ProofBatch0063 ProofBatch0076 ProofBatch0058 ProofBatch0016 ProofBatch0049 ProofBatch0038 ProofBatch0026 ProofBatch0006 ProofBatch0037 ProofBatch0036 ProofBatch0024 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0022 ProofBatch0021 ProofBatch0048 ProofBatch0072 ProofBatch0059 ProofBatch0060 ProofBatch0025 ProofBatch0012 ProofBatch0045 ProofBatch0075 ProofBatch0095 ProofBatch0086 ProofBatch0074 ProofBatch0087 ProofBatch0011 ProofBatch0007 ProofBatch0003 ProofBatch0008 ProofBatch0093 ProofBatch0105 ProofBatch0078 ProofBatch0073 ProofBatch0077 ProofBatch0103 ProofBatch0071 ProofBatch0079 ProofBatch0041 ProofBatch0088 ProofBatch0104 ProofBatch0089 ProofBatch0084 ProofBatch0028 ProofBatch0094 ProofBatch0097 ProofBatch0108 ProofBatch0083 ProofBatch0027 ProofBatch0019 ProofBatch0102 ProofBatch0020 ProofBatch0092 ProofBatch0109 ProofBatch0099 ProofBatch0082 ProofBatch0080 ProofBatch0098 ProofBatch0107 ProofBatch0091 ProofBatch0062 ProofBatch0100 ProofBatch0101 ProofBatch0096 ProofBatch0064.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz2a00.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qz1bd Qz45e Qza0c Qz3c6 Qza07 Qz84d Qzd39 Qzd6c Qzd69 Qz12c Qz96 Qze13.
Import panLang.
Import Qz29ff Qz7af Qz465 Qzc8c Qz1ee Qz432 Qz1e3 Qz1d0 Qz1dd Qz1a0 Qz96.
Example mark_keeps_bo:
keeps_key(strlit "bo")system_mark_function system_mark_dec=true /\
forallb(Qz257.entry_ok(strlit "bo")system_mark_function)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_mark_keeps_early_fields {F}(start s t:state 64 F)lower out hp ret bo arr idx bs pl rows n:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start system_mark_dec s ->
has_word s(strlit "out")out ->heap_ptr_at s hp ->valid_heap_mark hp ->
w2n out+48<=w2n hp ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
block_payload_words s pl rows n bs ->output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] ->
evaluate(system_mark_dec,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
block_payload_words t pl rows n bs /\output_fields t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros M B U P Site Out H Valid Room Earlier BsEnd
(Bs & PlLow & PlEnd & Rlo & Rend & Row & Count) (Bo & BoEnd & _ & Fields) Run Cut.
destruct(system_mark_allocated_footprint start s t lower out hp ret M B U P Site Out H Valid Run Cut)
as(top & Top & Al & Range & Dom & Byte & Names & Keep).
assert(Word:forall (ptr:word 64) off,w2n ptr+off+8<=w2n out ->
gas_cell t ptr off=gas_cell s ptr off).
{ intros ptr off Lo;unfold gas_cell;apply Keep.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
split.
- split;[rewrite Names by(now left);exact Bs|];repeat split;try assumption;rewrite Word by lia;assumption.
- split;[rewrite(run_keeps_key _ _ (proj2 mark_keeps_bo)(system_mark_dec,s)(path_code _ _ (proj1 M) _ _ Site)(proj1 mark_keeps_bo)_ _ Run);exact Bo|].
split;[exact BoEnd|split;[exists top;split;[exact Top|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & D & Value);split;[exact Fit|split;[now rewrite Dom|]].
change(gas_cell t bo off=panSem.Word v);rewrite Word by lia;exact Value.
Qed.
End Qz2a00.

Module Qz2a01.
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
Import Qz1569.
Theorem packet_frame_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top msg fence first owns packet bytes:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->ceiling<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow Tables Own Packet Ceiling Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(heap_ptr_at s hh)in Hh;unfold heap_ptr_at in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->reusable_instance_ready s hp r /\apart_from owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_introl I))))|apply(proj1(Full r(in_or_app _ _ _ (or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))|apply(proj1(Full r(in_or_app _ _ _ (or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(proj1 Reads b len Piece);apply Write;[lia|left;lia]. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(proj2 Reads index Name (conj Base(conj W(conj Wide Live))) b len Seg);destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|left;lia]. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qz2a01.

Module Qz2a02.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qz1bd Qz45e Qza0c Qz3c6 Qza07 Qz84d Qzd39 Qzd6c Qzd69 Qz12c Qz96 Qze13.
Import panLang.
Import Qz29ff Qz7af Qz465 Qzc8c Qz1ee Qz432 Qz1e3 Qz1d0 Qz1dd Qz1a0 Qz96.
Import Qz18d1 Qz18d0 Qz2a00 Qz1583 Qzd02 Qz1566 Qz84f Qz15ad.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a01 Qz1569 Qzf20 Qz1568 Qz15d1 Qz29ff Qzd7d Qzd80.
Import Qz156a.
Import Qza14.
Theorem timed_mark_reusable_prior_catalog input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
reached Qz15.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys system_mark_dec mark ->evaluate(system_mark_dec,mark)=(Some(panSem.Return rv),last) ->
state_frame fin=state_frame last ->system_builder_geometry sys bs tx arr buf floor ->
journal_output_state sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
has_word mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
block_payload_words mark pl rows n bs ->output_fields mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
runtime_tables_owning mark bs tx msg fence first owns ->runtime_catalog_apart_from_packet mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
prior_withdrawal_catalog fin bo arr pl rows n bs cell.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0 & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as <-.
pose proof Read as(_ & _ & Sponge & _).
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(system_mark_keeps_early_fields start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay & OutF).
destruct(system_mark_allocated_footprint start mark last lower out hp rv M Base U P Site Out H Valid Done CutLast)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n out \/w2n out+(w2n stop-w2n out)<=w2n a) ->memory last a=memory mark a).
{ intros a Small Away;apply Write;[exact Small|intros ->;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(reserved_tables_across_packet mark last bs tx msg fence first hp top owns out _ Tables H Top AlTop Span Msg Own
(Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl)))Dom Byte Same)as Tlast.
pose proof(separated_packet_frame_keeps_runtime_catalog mark last bs pl rows n bo arr tx log buf cell directory floor hp top msg fence first owns out _ (path_mapped _ _ _ _ M Site)
Catalog H Top (proj1 Span)Tables Own Msg (Names _(or_intror(or_intror(or_introl eq_refl))))(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Dom Byte Same)as C.
pose proof(runtime_tables_with_packet last bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first out stop Tlast)as G.
destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Sys (reached_root _ _))as(b & B & Key).
rewrite Bs in B;injection B as <-.
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Code.
assert(Mlast:mapped last).
{ destruct(evaluate_invariants _ _ _ _ Done)as(DomLast & _ & _ & _ & _ & _ & CodeLast & _).
pose proof(path_mapped _ _ _ _ M Site)as Mmark;split;[rewrite CodeLast;exact(proj1 Mmark)|rewrite DomLast;exact(proj2 Mmark)]. }
apply(prior_withdrawal_catalog_frame last fin bo arr pl rows n bs cell Mlast Frame).
refine(reusable_system_catalog_after_return sys last bs pl rows n bo arr tx log buf cell directory floor oldidx idx (w2n top)msg fence first Geo Journal Key Bs Log _ OutF Pay G C).
intros key0 Member;change(FLOOKUP(globals(state_frame last))key0=FLOOKUP(globals sys)key0).
rewrite <-Frame;exact(system_return_catalog_keys sys fin rv Code Run key0 Member).
Qed.
End Qz2a02.

Module Qz2a03.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qz1bd Qz45e Qza0c Qz3c6 Qza07 Qz84d Qzd39 Qzd6c Qzd69 Qz12c Qz96 Qze13.
Import panLang.
Import Qz29ff Qz7af Qz465 Qzc8c Qz1ee Qz432 Qz1e3 Qz1d0 Qz1dd Qz1a0 Qz96.
Import Qz18d1 Qz18d0 Qz2a00 Qz1583 Qzd02 Qz1566 Qz84f Qz15ad.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a01 Qz1569 Qzf20 Qz1568 Qz15d1 Qz29ff Qzd7d Qzd80.
Import Qz156a.
Import Qza14.
Import Qz2a02 Qz12c.
Theorem timed_mark_catalog_and_count input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
reached Qz15.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys system_mark_dec mark ->evaluate(system_mark_dec,mark)=(Some(panSem.Return rv),last) ->
state_frame fin=state_frame last ->system_builder_geometry sys bs tx arr buf floor ->
journal_output_state sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
has_word mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
block_payload_words mark pl rows n bs ->output_fields mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
runtime_tables_owning mark bs tx msg fence first owns ->runtime_catalog_apart_from_packet mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
prior_withdrawal_catalog fin bo arr pl rows n bs cell /\gas_cell fin bo 64=panSem.Word idx.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0 & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as <-.
pose proof Read as(_ & _ & Sponge & _).
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(system_mark_keeps_early_fields start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay & OutF).
split.
- exact(timed_mark_reusable_prior_catalog input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower
D U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext Tables Catalog).
- destruct OutF as(_ & _ & _ & ReadFields).
destruct(ReadFields 64 idx (or_intror(or_introl eq_refl)))as(_ & _ & Count).
unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory fin=memory last);exact Count.
Qed.
End Qz2a03.

Module Qz2a04.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef.
Import Qz1bd Qz45e Qza0c Qz3c6 Qza07 Qz84d Qzd39 Qzd6c Qzd69 Qz12c Qz96 Qze13.
Import Qz84f.
Import Qz15ad Qz15ae Qz1583.
Import Qzd04 Qzff3 Qz9af Qz1d0 Qza0 Qz7b0 Qz432 Qz1a0 Qz209.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz15af Qzf20.
Theorem recover_runtime_early_fields {F}(en mark:state 64 F)bs pl rows n bo arr tx buf floor oldidx msg fence first owns:
code en=guest_table ->reached body en Qz7af.system_mark_dec mark ->
system_builder_geometry en bs tx arr buf floor ->
runtime_tables_owning mark bs tx msg fence first owns ->
block_payload_words en pl rows n bs ->journal_output_state en bo arr oldidx ->
(forall a,system_early_catalog_cells pl bo a ->memory mark a=memory en a) ->
block_payload_words mark pl rows n bs /\output_fields mark bo(w2n arr+128)[(56,arr);(64,oldidx)].
Proof.
intros C At [Buf Order K End Al High Floor]
(hp & old & fresh & warm & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bmark & _)
(Bs & P & PE & R & RE & Row & Count) (h & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _) Keep.
split.
- split;[exact Bmark|];repeat split;try assumption;unfold gas_cell;rewrite Keep by(unfold system_early_catalog_cells;cbn[List.In];tauto);assumption.
- destruct Out as(Bo & Bound & _ & Fields).
assert(Bname:FLOOKUP(globals mark)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ exact(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) At)). }
split;[now rewrite Bname|split;[exact Bound|split;[exists hp;split;[exact H|lia]|]]].
intros off v I;destruct(Fields off v I)as(Fit & Dom & Read);split;[exact Fit|split;[now rewrite(reached_domain _ _ _ _ At)|]].
unfold gas_cell;rewrite Keep;[exact Read|].
unfold system_early_catalog_cells;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
Qed.
End Qz2a04.

Module Qz2a05.
Import Qzd14 Qzd79 Qza01.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Lemma returning_ext_target {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(system_after_new,s)=(Some(panSem.Return ret),t) ->
exists target,has_word s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(shaped_one arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import Qzcf7.
Import Qze76.
Theorem returning_system_first_mark input ctxt s0 k sys fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
exists mid mark after target,evaluate(Qz9ab.fresh_tx_call,sys)=(None,mid) /\
has_word sys(strlit "target")target /\state_frame mark=state_frame mid /\has_word mark(strlit "addr")target /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached (function_body guestFn_process_unchecked_system_transaction)sys(after_account_mark(function_body guestFn_get_account_optional))after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\system_code_continuation sys result fin target ret.
Proof.
intros D start At Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
change(evaluate(Seq Qz9ab.fresh_tx_call system_after_new,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(returning_sequence Qz9ab.fresh_tx_call _ _ _ _ eq_refl Run)as(mid & Fresh & Tail).
assert(R:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(mapped_preserved _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret (proj1 Mm) Tail)as(target & Key).
assert(KeyS:has_word sys(strlit "target")target).
{ destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold has_word in Key|-*;rewrite Names in Key;exact Key. }
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached (function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(ext_return_code_memory _ _ _ _ target ev SiteEx (proj1 Mm) eq_refl Call)as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
assert(Done:after_code_constructor sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs1 & b1 & ls1 & rt1 & val1 & end1 & last1 & A1 & L1 & E1 & T1 & Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as <-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as <- <-;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as <-;now rewrite Close.
}
assert(Cont:system_code_continuation sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
exists mid,mark,after,target;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact AfterAt|exists result,value;auto]]]]]].
Qed.
End Qz2a05.

Module Qz2a06.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qzafa Qz9cd Qz9d9 Qz989 Qzd10 Qz818.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem system_two_marks_with_code_row input ctxt s0 k sys fin lower bo off ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->
exists st last rv target,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\has_word st(strlit "addr")target /\
memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w /\(exists owner tab stop,code_row_at st owner tab stop /\w2n bo+88<=w2n owner /\w2n owner+72<=w2n tab /\allocated_through(w2n stop)(globals st) /\heap_ptr_at sys owner /\block_prefix_frame sys st owner) /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Name Small;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_mark input ctxt s0 k sys fin ret D At Run)
as(mid & mark & after & target & Fresh & Target & Frame & Addr & Mark & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qzafb.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))
by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));rewrite Entry;exact Ts).
assert(Hp2:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Entry;exact H).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(two_marks_older_block_words start sys mid mark after second st target lower owner hp M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Ts2 Hp2 U P Time)as(Old & Keep).
destruct(block_record_above_sponge _ _ start sys lower system_after_record M (declaration_base _ _ _ D) U P At Time)as(b & h & G & Hp & BoLo & BoFit & Cap).
rewrite Name in G;injection G as <-;unfold heap_ptr_at in Old;rewrite Old in Hp;injection Hp as <-.
assert(Sponge:112<=w2n sponge_frontier)by(vm_compute;discriminate).
destruct(Keep ltac:(lia))as(_ & _ & _ & Words).
assert(Pos:w2n(bo+n2w off)%w=w2n bo+off)by(apply frame_slot_offset;pose proof(w2n_lt owner);lia).
assert(Word:memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w)by(apply Words;lia).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto) ltac:(change(48<=72);lia))as(ct & limit & Row & Gap & Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (mark_read_call 8 "addr",second) (proj1 Ms) eq_refl _ _ Second);exact Ts2. }
assert(Rs:stored_record_table st owner ct limit code_row).
{ apply(live_mark_keeps_later_row second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first [change(48<=72);lia|unfold table_key_width;lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Entry;exact Src|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Entry;exact Live|change(stored_record_table(state_frame second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:allocated_through(w2n limit)(globals st)).
{ apply(mark_heap_credit (w2n limit) _ (proj1 mark_heap_checks) second st _ Ms ltac:(exists hp;split;[exact Hp2|lia]) Second Logic.I). }
exists st,last,rv,target;split;[exact St|split;[exact Read|split;[lia|split;[exact AddrS|split;[exact Word|split]]]]].
- exists owner,ct,limit;split;[exact(conj TsS Rs)|split;[lia|split;[lia|exact(conj Credit(conj Old(Keep ltac:(lia))))]]].
- exists result;auto.
Qed.
End Qz2a06.

Module Qz2a07.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz306 Qz26 Qz45f Qz1dd Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qz1a0 ProtectedGlobal.
Import Qzff9 Qz84f Qz9f8 Qz1b8 Qz257 Qz9b0 Qz1d2 Qz1e2 Qzff3 Qz5d7 Qz5d5 Qz5d6 Qz5d4 Qz7b4.
Import Qz7d2 Qz1107 Qz1e3 Qz29f6 Qz9cc.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition lookup_workspace_observer(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional" \/ f=strlit "memeq" \/ f=strlit "htab_get")
|_=>false end.
Example lookup_workspace_sites:forallb(excluded_entry lookup_workspace_observer Qz5d5.writer_family)(functions guestAst)=true /\
lookup_workspace_observer after_block_read=true /\lookup_workspace_observer(function_body guestFn_get_code)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_lookup_workspaces {F} p0(start sys en:state 64 F) lower bo:
lookup_workspace_observer p0=true ->
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start sys_body sys ->reached sys_body sys p0 en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
pointer_property(above_floor(w2n bo+88))en /\w2n sponge_frontier<=w2n bo /\
exists key buf,w2n key+64<=w2n bo /\w2n buf+64<=w2n bo /\forall p st,reached p0 en p st ->
FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)nibble_key=Some(ValWord buf) /\
keccak_scratch_layout st sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Observe M B U P Root Visit Time Name;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(T:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);lia).
destruct(observed_block_allocation _ _ start sys lower system_after_record M B U P Root T)as(b & init & Bo & I & Hp & From).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers sys_body=true) Visit)),Bo in Name;injection Name as Eq;subst b.
destruct(block_record_above_sponge _ _ start sys lower system_after_record M B U P Root T)as(b & h & G & H & Front & Room & Cap).
rewrite Bo in G;injection G as Eq;subst b.
split;[refine(observed_output_floor lookup_workspace_observer sys_body sys en p0 (w2n bo+88) (proj1 lookup_workspace_sites) C (proj2 ext_floor_checks) _ Visit Observe);exists h;auto|].
split;[exact Front|].
destruct(output_storage_key start init bo M B I Hp)as(key & KLow & K).
destruct(output_nibble_workspace start init bo M B I Hp)as(buf & NLow & N).
exists key,buf;split;[exact KLow|split;[exact NLow|intros p st At]].
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ From (Qz1e3.reached_trans _ _ _ _ _ _ Visit At))as Path.
exact(conj(K _ _ Path)(conj(N _ _ Path)(output_descendant_sponge start init st output_init p M B eq_refl I Path))).
Qed.
End Qz2a07.

Module Qz2a08.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz7b0 Qz34e Qz310 Qz342 Qzffc Qz7ad.
Import Qz348 Qz7b5 Qzffd Qz350 Qz1db Qz248 Qz33f Qz7b4 Qz7b3 Qz209.
Import Qzffe Qz9b0 Qz4b6 Qzfff Qz2ec Qzb2e Qza14 Qz509 Qz197 Qz459 Qz30c.
Example receipt_call_dominates_merge:
forallb(cut_entry transaction_route_mark tx_merge_marker(fun _=>true))(functions guestAst)=true /\
before_cut transaction_route_mark tx_merge_marker(fun _=>true) Qz15.entry_call=true /\
before_cut transaction_route_mark tx_merge_marker(fun _=>true) tx_merge_body=false /\
guest_sites transaction_route_mark Qz15.entry_call=[invoke_message] /\
incoming_slot tx_merge_marker(strlit "out")message_continuation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guestAst guest_table message_continuation tx_merge_body message_wrapper.
Theorem matching_receipt_call {F}(start before:state 64 F):
code start=guest_table ->reached Qz15.entry_call start tx_merge_body before ->
exists site ls ret out,
let en:=set_locals ls(dec_clock site)in
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached Qz15.entry_call start invoke_message site /\
Qz1d0.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) /\
reached Qz15.entry_call start message_wrapper en /\reached Qz15.entry_call start message_continuation caller /\
reached message_continuation caller tx_merge_body before /\has_word before(strlit "out")out /\clock before<=clock ret.
Proof.
intros C At;destruct receipt_call_dominates_merge as(Closed & Root & Bad & Only & Slot).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad At)as(p & site & Tag & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Tag)as In;rewrite Only in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Seen)as Cs.
destruct system_out_excludes_transaction as(Ex & _ & Mark & _).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & caller & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|].
unfold invoke_message in Edge;inversion Edge;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _ =>
pose proof(excluded_body _ _ Ex _ _ _ _ _ _ Cs H (eq_refl:outside_transaction_entry(strlit "process_message_call")=true))as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ Cs Edge) No Tail);congruence.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof H as(vs & A & L & _)end.
unfold lookup_code in L;rewrite Cs,output_wrapper_decl in L;destruct(_ && _)%bool in L;[injection L as Body Loc Shape;subst|discriminate].
destruct(shaped_one val ltac:(congruence))as(out & ->).
pose proof(child_code _ _ _ _ Cs Edge)as Cc.
pose proof(spine_caller_path _ _ Ex _ receipt_spine_checked _ _ _ Cc Tail Mark)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way Slot)as Name.
match goal with H:Qz1d0.entry_call _ _ _ _ ?ls _,R:evaluate(_,_)=(Some(panSem.Return _),?ret) |- _=>exists site,ls,ret,out end;
cbn zeta;split;[exact Seen|split;[assumption|split;[assumption|split;[eapply reached_child;[exact Seen|eapply bound_run;eassumption]|]]]].
split;[eapply reached_child;eassumption|split;[exact Tail|split;[unfold has_word;rewrite Name;apply bind_same|exact(path_clock_bound _ _ _ _ Tail)]]].
Qed.
End Qz2a08.

Module Qz2a09.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Import Qzb4 Qz1006 Qz1855 Qz78e.
Import Qz2a08 Qz14c9 Qz7b1 Qz7d9 Qzffd.
Import Qz350 Qz50f Qze80 Qz9cb Qze7d Qz4b6 Qz351 Qz509 Qz2be Qz9b0 Qz5d5 Qz2222.
Definition system_environment_start (p:prog 64):=match p with
|DecCall _ _ f [] (Seq (Store _ (Var Global g)) _) =>bool_decide(f=strlit "te_new") && bool_decide(g=strlit "vm_system_address")
|_=>false end.
Example system_environment_after_record:
forallb(cut_entry alloc_output_mark system_environment_start before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark system_environment_start before_block_output Qz15.entry_call=true /\
before_cut alloc_output_mark system_environment_start before_block_output system_ext_tail=false /\
forallb(excluded_entry system_environment_start Qz5d5.writer_family)(functions guestAst)=true /\
excludes_site system_environment_start Qz5d5.writer_family allocate_output=true /\
forallb(excluded_entry system_environment_start clear_family)(functions guestAst)=true /\excludes_site system_environment_start clear_family clear_output=true /\
system_environment_start output_init=false /\system_environment_start(Seq clear_output output_tail)=false /\system_environment_start system_ext_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2a09.

Module Qz2a0a.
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
Import Qzd1f.
Theorem code_lookup_prior_word {F}(s t:state 64 F)hp owner tab stop buf ret a:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
w2n buf+52<=w2n a ->w2n a+8<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor AfterKey Older Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun mg=>fst mg a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & Wz)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0048.Qzafb.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
assert(Fr:=empty_mark_byte_frame u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun mg=>fst mg a) All:memory t a=memory mid a).
rewrite(Fr a ltac:(left;lia));change(memory z a=memory s a);rewrite Wz by(right;lia).
exact(f_equal(fun mg=>fst mg a) Before).
Qed.
End Qz2a0a.

Module Qz2a0b.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qzc7 Qz7d2.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzd10.


Import Qz9cd Qz818 Qz81b.
Import Qzf12 Qzd81 Qzd8d Qz989 Qz9a9.
Definition reusable_read_record {F}(en:state 64 F) bo owner tab:=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 (table_address r) /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\Qza12.table_stride r=24 /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
table_outside_segment base bytes (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qza12.table_stride r).
Theorem reusable_read_preserves_row_word {F}(en fin:state 64 F)bo off owner tab stop val:
mapped en ->code_row_at en owner tab stop ->off+8<=72 ->reusable_read_record en bo owner tab ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->
code_row_at fin owner tab stop /\memory fin(bo+n2w off)%w=memory en(bo+n2w off)%w.
Proof.
intros M (Ts & Row) Small (bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Outside) Mark.
destruct(returning_block_mark en fin bs (table_address r) val (proj1 M) Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
set(regions:=fun (base:word 64)(bytes:N)=>(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88)).
assert(Ranges:forall b n,regions b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n In;destruct(Outside b n In)as(Lo & Hi & _);unfold regions in In;intuition lia. }
assert(Cells:forall b n a,regions b n ->contained_word b n a ->memory fin a=memory en a).
{ intros b n a In Cell;destruct(Outside b n In)as(Lo & Hi & Apart).
change(memory(state_frame fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:reusable_instance_ready u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame en u hp hp (table_address r) (table_bytes r) (Qza12.table_stride r) 3 (table_arrays_at r) Content (N.le_refl _) Width Stride).
- exact(f_equal (@memaddrs 64 _) Entry).
- exact(f_equal (@be 64 _) Entry).
- intros b0 n0 cell Seg At;change(memory(state_frame u)cell=memory en cell);now rewrite Entry. }
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Entry).
rewrite(reusable_set_segment u z hp r key (n2w 1) rv Ru Hu Cap Mu T K V Call b n a Lo (proj1(proj2(Ranges b n In))) Hi Apart Cell).
change(memory(state_frame u)a=memory en a);now rewrite Entry. }
split.
- split.
+ rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (record_read,en) (proj1 M) eq_refl _ _ Mark);exact Ts.
+ apply(protected_transaction_row en fin owner tab stop (Build_record_table 40 52 56 8) hp regions (proj1(evaluate_invariants _ _ _ _ Mark)) Row ltac:(change(48<=72);lia));unfold regions;intuition.
- assert(In:regions bo 72)by(unfold regions;auto).
destruct(Ranges _ _ In)as(_ & _ & Hi);apply(Cells bo 72 _ In);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2a0b.

Module Qz2a0c.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qzc7 Qz7d2.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzd10.


Import Qz9cd Qz818 Qz81b Qz9a9 Qz2a0b.
Definition live_system_read_segments {F}(en:state 64 F) target bo owner tab:=
exists block bs heap owns,
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 block /\
owned_heap_table en heap block 20 24 (separated_segments owns block 24) /\
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) /\
owns bo 72 /\owns owner 72 /\owns tab 88 /\
(forall a,query_words target 20 a ->exists base bytes,owns base bytes /\contained_word base bytes a) /\
w2n target+20<=dimword 64 /\heap_ptr_at en heap /\aligned 3 heap /\w2n heap<=w2n heap_limit /\sourceBase<=w2n block.

Definition system_read_segments {F}(en:state 64 F) target bo owner tab:=
(exists bs block frontier,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
leaf_table_slot en bs 72 block /\empty_owned_table en frontier block 20 24 no_segments /\w2n frontier<=w2n bo) \/
(live_system_read_segments en target bo owner tab \/ reusable_read_record en bo owner tab).

Theorem matched_block_lookup_code_row input ctxt s0 k sys st last lower bo off target owner tab stop rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->reached body sys block_lookup_tail st ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
code_row_at st owner tab stop ->has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->system_read_segments en target bo owner tab) ->
code_row_at last owner tab stop /\memory last(bo+n2w off)%w=memory st(bo+n2w off)%w.
Proof.
intros D start Sys At U P Time Name Small Old Gap Credit Row Addr Run Physical.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Ms.
destruct(block_lookup_frame_reached_read _ st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- split;[change(code_row_at(state_frame last)owner tab stop)|change(memory(state_frame last)(bo+n2w off)%w=memory st(bo+n2w off)%w)];now rewrite Eq.
- assert(Re:code_row_at en owner tab stop)by(change(code_row_at(state_frame en)owner tab stop);now rewrite Entry).
pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof Credit as Floor0;destruct Floor0 as(h0 & H0 & Size0 & Cap0).
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt h0);lia).
assert(Both:code_row_at fin owner tab stop /\memory fin a=memory en a).
{ destruct(Physical en MarkAt Entry Key)as[(bs & block & frontier & Bs & Slot & Empty & Before)|Live].
- split.
+ apply(code_row_after_empty_read en fin owner tab stop val Me Re);[|exact Mark].
exists bs,block,frontier;repeat first [exact Bs|exact Slot|exact Empty|split];try lia.
rewrite frame_slot_offset by(pose proof(w2n_lt h0);lia);lia.
+ destruct(empty_block_read_frame en fin bs block frontier 20 24 val Me Bs Slot Empty Mark)as(_ & _ & Cells);apply Cells;lia.
- destruct Live as[Live|Reusable];[|exact(reusable_read_preserves_row_word en fin bo off owner tab stop val Me Re Small Reusable Mark)].
destruct Live as(block & bs & heap & owns & Bs & Slot & Table & Range & Bo & Owner & Header & Query & FitK & Heap & Al & CapH & Low).
pose proof(owned_block_read_frame en fin bs block heap target val owns Me Bs Slot Key Table Range Query FitK Heap Al CapH Low Mark)as(_ & Gl & Cells).
split.
+ destruct Re as(Ts & Empty);split;[rewrite Gl by(left;reflexivity);exact Ts|].
exact(protected_transaction_row en fin owner tab stop (Build_record_table 40 52 56 8) heap owns (proj1(evaluate_invariants _ _ _ _ Mark)) Empty ltac:(change(48<=72);lia) Owner Header Range Cells).
+ pose proof(Range _ _ Bo)as Span.
apply(Cells bo 72 a Bo);unfold contained_word;lia. }
destruct Both as(Rf & W).
assert(Ce:allocated_through(w2n stop)(globals en))by(change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Entry).
pose proof(mark_heap_credit (w2n stop) _ (proj2 mark_heap_checks) en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:allocated_through(w2n stop)(globals before))by(change(allocated_through(w2n stop)(globals(state_frame before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
assert(Rb:code_row_at before owner tab stop)by(change(code_row_at(state_frame before)owner tab stop);now rewrite Next).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) Here));exact Name).
destruct(system_lookup_workspaces after_block_read start sys before lower bo (proj1(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
split.
+ change(code_row_at(state_frame last)owner tab stop);rewrite Exit;change(code_row_at done_ owner tab stop).
exact(initialized_witness_code_row input ctxt s0 k before done_ hp nib owner tab stop lower rv D
(Qz1e3.reached_trans _ _ _ _ _ _ Sys Here) Rb H Cap ltac:(lia) ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) U P Read ltac:(lia)).
+ pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D (Qz1e3.reached_trans _ _ _ _ _ _ Sys Here) H Cap ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) U P Read ltac:(lia))as Witness.
change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a).
rewrite(witness_word_kept before done_ a rv (path_code _ _ (proj1 Ms) _ _ ReadAt) Witness Read).
change(memory(state_frame before)a=memory st a);rewrite Next;change(memory fin a=memory st a);rewrite W.
change(memory(state_frame en)a=memory st a);now rewrite Entry.
Qed.
End Qz2a0c.

Module Qz2a0d.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qzc7 Qz7d2.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz2a0a Qzafd.


Import Qz2a0c.
Definition system_block_lookup_ownership {F}(sys:state 64 F) lower bo:=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->has_word st(strlit "addr")target ->code_row_at st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
heap_ptr_at sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->system_read_segments en target bo owner tab.
End Qz2a0d.

Module Qz2a0e.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz5e2 Qz7ad Qz7ca Qz30c Qzd0c Qz9d9 Qzd0d Qzd0e Qzd0f Qzd10 Qz432 Qzd11 Qz9d8 Qz9e8 Qz9f8 Qz45e.
Import Qzd04 Qzd13 Qzafd Qz84f.
Import Qzb14 Qz9db.
Import Qzd03.
Import Qza03.
Import Qz45f Qz26 Qz1dd Qza14 Qzcf4.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import Qz96 Qzd66 Qzd2e Qzd2d Qzd01 Qza04 Qza02.
Import Qza07 Qza08 Qza06 Qza0b Qzd67 Qzd0a Qzd1a Qz9af Qz257 Qzcac.
Import Qzd2f.
Import Qzd68.
Import Qzd0b Qz819.
Theorem request_lookup_region_word (checked:bool) input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(request_system_body checked)sys ->
reached(request_system_body checked)sys block_lookup_tail st ->
has_word sys(strlit "target")key ->has_word st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
owned_block_read_layout st cap bs tab owns ->w2n cap+24<=w2n hp ->
heap_ptr_at st hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
forall base bytes a,owns base bytes ->contained_word base bytes a ->w2n bs<=w2n a ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds base bytes a Member Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Site)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail st st t key rv (reached_root _ _) (proj1 Ms) Key Run)as[Frame|(en & fin & before & last & v & At & Frame & KeyE & Mark & Next & _ & After & End & Exit)].
- change(memory(state_frame t)a=memory(state_frame st)a);rewrite Frame;reflexivity.
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact Ms).
assert(Re:owned_block_read_layout en cap bs tab owns)by(change(owned_block_read_layout(state_frame en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs & Slot & Low & Gap & Fit & _).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(checked_target_before_block input ctxt s0 k sys key D Root Target)|exact(initialized_system_target_before_block input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner & Bo & Older).
pose proof(reached_trans _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")after_init_name(request_system_body checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzcac.block_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) C MarkSite)),Bo in Bs;injection Bs as <-.
destruct(record_owned_block_read en fin hp owner tab key v owns Me (enlarge_block_cap en cap hp owner tab owns Re ltac:(lia)) He Al Hi Bounds KeyE (older_block_key en hp tab key ltac:(lia) ltac:(lia)) Mark)as(markhp & Hm & Am & Span & Rm).
destruct(Bounds base bytes Member)as(Lo & Min & Top).
pose proof(owned_block_mark_words en fin cap owner tab hp v owns Me Re ltac:(lia) He Hi Mark base bytes Member Lo Min Top a Cell)as KeepMark.
assert(Rb:owned_block_read_layout before markhp owner tab owns)by(change(owned_block_read_layout(state_frame before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:heap_ptr_at before markhp)by(change(heap_ptr_at(state_frame before)markhp);rewrite Next;exact Hm).
pose proof(reached_return_time _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(checked_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))|exact(returned_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))]):exists stop,heap_ptr_at last stop /\ w2n markhp<=w2n stop<=w2n heap_limit /\block_read_layout last stop owner tab /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop & H & Lim & L & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
assert(Rl:owned_block_read_layout last markhp owner tab owns)by(apply(block_middle_frame before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
change(memory(state_frame t)a=memory(state_frame st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by(unfold contained_word in Cell;lia).
change(memory(state_frame before)a=memory en a);rewrite Next;exact KeepMark.
Qed.
End Qz2a0e.

Module Qz2a0f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz5e2 Qz7ad Qz7ca Qz30c Qzd0c Qz9d9 Qzd0d Qzd0e Qzd0f Qzd10 Qz432 Qzd11 Qz9d8 Qz9e8 Qz9f8 Qz45e.
Import Qzd04 Qzd13 Qzafd Qz84f.
Import Qzb14 Qz9db.
Import Qzd03.
Import Qza02 Qza03.
Import Qz26 Qz45f Qzd19 Qza09 Qzcf8 Qzd1c Qzd1d.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzd15.
Import Qz17e4 Qzd1e Qza0b Qza07 Qza08 Qzd0b Qz96.
Import Qzd32 Qzd18 Qzd68 Qz9d2.
Import Qz2a0e Qz819 Qzd14 Qz12c.
Theorem checked_invocation_protected_entry input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock wrapper ->
exists lookup codefin cv ready owner addr ct ce cur,
reached Qz15.entry_call start(function_body guestFn_process_checked_system_transaction)sys /\
reached(function_body guestFn_process_checked_system_transaction)sys(function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(function_body guestFn_process_checked_system_transaction)sys checked_after_code ready /\
follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\state_frame ready=state_frame codefin /\
heap_ptr_at sys owner /\clock wrapper<=clock sys /\
forall bs tab prior,owned_block_read_layout sys owner bs tab prior ->
(forall b n,prior b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n owner) ->
exists next,heap_ptr_at lookup next /\w2n cur<=w2n next<=w2n heap_limit /\
code_row_at lookup owner ct ce /\separated_address_row lookup owner addr cur ct ce /\
owned_block_read_layout lookup next bs tab (protected_system_regions prior owner cur) /\
forall b n a,prior b n ->contained_word b n a ->w2n bs<=w2n a ->memory lookup a=memory sys a.
Proof.
intros D start Site Path U P Cut.
destruct(checked_invocation_lookup_prefix input ctxt s0 k sys wrapper lower D Site Path U P Cut)as(st & fin & rv & lookup & codefin & cv & ready & target & owner & addr & ct & ce & cur & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & SysTarget & Target & Base & SysTime & Cr & Ar & FinFrame & Prefix & Carry & Slice & AM).
exists lookup,codefin,cv,ready,owner,addr,ct,ce,cur;do 8(split;[assumption|]).
intros bs tab prior Rows Bounds.
pose proof Rows as(_ & _ & Low & Gap & Fit & _).
assert(Floor:112<=w2n owner)by(assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
set(owns:=protected_system_regions prior owner cur).
pose proof(prefix_keeps_owned_block sys st owner owner bs tab owns (Prefix Floor)(N.le_refl _)(protect_fresh_transaction sys owner cur bs tab prior Rows))as St.
pose proof Ar as(_ & _ & O & T & CE & Limit & _).
assert(Sizes:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n cur).
{ intros b n [Old|(H & S & _ & E)];[destruct(Bounds b n Old)as(H & S & E)|];repeat split;lia. }
destruct(request_system_owned_lookup true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia) U P St ltac:(lia) Ptr Al Hi Sizes)as(h & H & Lim & RowsF & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Af:separated_address_row fin owner addr cur ct ce)by(apply(separated_address_frame st fin owner addr cur ct ce Ar Ts Dom Byte);intros;apply Keep;lia).
assert(Cf:code_row_at fin owner ct ce).
{ apply(code_row_frame_cells st fin owner ct ce Cr Ts Dom);unfold gas_cell;intros;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt cur);lia);lia. }
destruct(AM h H Lim Af)as(next & Np & More & An).
destruct(Slice h h bs tab H (proj2 Lim)(N.le_refl _)(owned_block_layout_forget _ _ _ _ _ RowsF))as(other & Ho & _ & Bl).
destruct(FinFrame h H (proj2 Lim))as(Dl & El & Ml).
exists next;split;[exact Np|split;[lia|split;[exact(Carry Cf)|split;[exact An|]]]].
split.
- apply(enlarge_block_cap lookup h next bs tab owns);[|lia].
apply(block_middle_frame fin lookup h bs tab owns RowsF);[rewrite(proj1 Bl),(proj1 RowsF);reflexivity|exact Dl|exact El|intros;apply Ml;lia].
- intros b n a Member Cell Above;destruct(Bounds b n Member)as(Blo & Bsz & Bend).
pose proof(request_lookup_region_word true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia) U P St ltac:(lia) Ptr Al Hi Sizes b n a (or_introl Member) Cell Above)as W.
rewrite Ml by(unfold contained_word in Cell;lia);rewrite W;destruct(Prefix Floor)as(_ & _ & _ & Words);apply Words;unfold contained_word in Cell;lia.
Qed.
End Qz2a0f.

Module Qz2a10.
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
Import Qzcfc Qzcf9 Qzcf0 Qzce7.
Import Qzcfa Qzcfb Qza0.
Import Qzd08 Qza07 Qza0b Qzd04 Qzd02 Qza01.
Import Qzd69 Qzd39.
Import Qzd6a Qzd6f.
Definition ordered_request_output {F}(s:state 64 F)bo arr idx:=request_output_state s bo arr idx /\
forall buf bs,FLOOKUP(globals s)sk_key=Some(ValWord buf) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n bs<=w2n bo /\w2n buf+64<=w2n bo.
End Qz2a10.

Module Qz2a11.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz5e2 Qz7ad Qz7ca Qz30c Qzd0c Qz9d9 Qzd0d Qzd0e Qzd0f Qzd10 Qz432 Qzd11 Qz9d8 Qz9e8 Qz9f8 Qz45e.
Import Qzd04 Qzd13 Qzafd Qz84f.
Import Qzb14 Qz9db.
Import Qzd03.
Import Qza02 Qza03.
Import Qz26 Qz45f Qzd19 Qza09 Qzcf8 Qzd1c Qzd1d.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzd15 Qzd14.
Import Qzd1e Qz50f Qza07 Qzd1f Qza0b Qzd19 Qzd20 Qzd13.
Import Qzd30 Qzd18 Qzd32 Qz9d2 Qzd08 Qzd09 Qzd16.
Import Qzd33 Qz2a0f Qz2a0a Qz2a10 Qzd6a Qzd39 Qzd3c.
Import Qzd69 Qzd6f Qz12c Qz819 Qz96.
Theorem checked_after_code_output input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_checked_system_transaction)sys ->
follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->
lower<=clock wrapper ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordered_request_output sys bo arr idx ->
exists ready hp,reached(function_body guestFn_process_checked_system_transaction)sys checked_after_code ready /\
follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\
ordered_request_output ready bo arr idx /\heap_ptr_at ready hp /\w2n hp<=w2n heap_limit.
Proof.
intros D start Root Path Cut U P ((base & buf & bs & tab & Hb & K & Low & OutGap & Fields & Rows) & Ordered).
pose proof(Ordered buf bs K(proj1 Rows))as(Below & Away).
destruct(checked_invocation_protected_entry input ctxt s0 k sys wrapper lower D Root Path U P Cut)as(lookup & fin & cv & ready & owner & addr & ct & ce & cur & _ & Look & Code & Visit & Route & Frame & Base & Time & Input).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(checked_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(key & actual & Ptr & Gap & Stable).
unfold heap_ptr_at in Ptr,Hb,Base;rewrite Base in Ptr,Hb;injection Ptr as <-;injection Hb as <-.
pose proof(Stable _ _ (reached_root _ _))as Sk;rewrite K in Sk;injection Sk as <-.
set(prior:=request_output_regions buf bo arr)in *.
destruct Fields as(Bo & Ends & (hp0 & Ptr0 & Fit & High) & Cells).
rewrite Base in Ptr0;injection Ptr0 as <-.
assert(Bounds:forall b n,prior b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n owner)by(intros b n [[-> ->]|[[-> ->]|[-> ->]]];repeat split;lia).
destruct(Input bs tab prior Rows Bounds)as(next & Pn & Room & Cr & Ar & Bl & Old).
pose proof Ar as(_ & _ & O & T & CEnd & Limit & _).
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Look).
pose proof(Stable _ _ Look)as Key.
destruct(initial_code_table_after_lookup lookup fin next owner ct ce buf cv Ml Pn (proj2 Room) Cr ltac:(lia) ltac:(lia) ltac:(lia) Key ltac:(lia) Code)as(Post & _).
set(owns:=protected_system_regions prior owner cur).
assert(Tab:owns ct (w2n ce-w2n ct))by(right;unfold block_middle;repeat split;lia).
pose proof(owned_block_code_lookup lookup fin next owner ct ce buf cv bs tab owns Ml Pn (proj2 Room) Cr ltac:(lia) ltac:(lia) ltac:(lia) Key ltac:(lia) Bl (or_introl(or_introl(conj eq_refl eq_refl)):owns buf 64) Tab Code)as Done.
assert(Hr:heap_ptr_at ready next)by(change(heap_ptr_at(state_frame ready)next);rewrite Frame;exact Post).
exists ready,next;split;[exact Visit|split;[exact Route|split;[|exact(conj Hr(proj2 Room))]]].
assert(Br:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 Qzd6f.output_tail_keeps_record) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key(strlit "bo")outside_block_execution(function_body guestFn_process_checked_system_transaction)=true) Visit));exact Bo. }
assert(RowsR:owned_block_read_layout ready next bs tab prior).
{ change(owned_block_read_layout(state_frame ready)next bs tab prior);rewrite Frame.
apply(block_ownership_restrict fin next bs tab owns prior);[intros;now left|exact Done]. }
pose proof(Stable _ _ Visit)as Sk.
split;[|intros buf' bs' K' B';rewrite Sk in K';injection K' as <-;rewrite(proj1 RowsR)in B';injection B' as <-;auto].
exists next,buf,bs,tab;split;[exact Hr|split;[exact Sk|split;[exact Low|split;[exact OutGap|split;[|exact RowsR]]]]].
split;[exact Br|split;[exact Ends|split;[exists next;split;[exact Hr|lia]|]]].
intros off value Member;pose proof(Cells off value Member)as(Sz & Dom & W);split;[exact Sz|split].
- rewrite(proj2(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Visit)),<-(proj2(path_mapped _ _ _ _ M Root));exact Dom.
- assert(Off:off=56 \/off=64)by(destruct Member as[E|[E|[]]];apply(f_equal fst)in E;cbn in E;auto).
assert(Addr:w2n(bo+n2w off)%w=w2n bo+off)by(apply frame_slot_offset;pose proof(w2n_lt owner);lia).
change(memory(state_frame ready)(bo+n2w off)%w=Word value);rewrite Frame.
change(memory fin(bo+n2w off)%w=Word value).
rewrite(code_lookup_prior_word lookup fin next owner ct ce buf cv (bo+n2w off)%w Ml Pn (proj2 Room) Cr ltac:(lia) ltac:(lia) ltac:(lia) Key ltac:(lia) ltac:(lia) ltac:(lia) Code).
rewrite(Old bo 72 (bo+n2w off)%w (or_intror(or_introl(conj eq_refl eq_refl))) ltac:(unfold contained_word;lia) ltac:(lia));exact W.
Qed.
End Qz2a11.

Module Qz2a12.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza2d Qza2e Qza31 Qz9b Qz1a0 Qz8a Qz22.
Import Qzd61 Qzb39 Qz2c1 Qz96 Qzd16 Qza08 Qzd0b Qzb.
Import Qz1e2 Qzd62 Qz1bd Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qza07 Qzd08 Qzd09 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef Qzd68.
Import Qzd69 Qzd6a.
Import Qz1488.
Import Qzd39 Qza0b Qz12c.
Lemma small_allocate_request_output {F}(s fin:state 64 F)bo arr idx rv:
code s=guest_table ->has_word s(strlit "n")(n2w 8) ->request_output_state s bo arr idx ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return rv),fin) ->
request_output_state fin bo arr idx.
Proof.
intros C N (hp & buf & bs & tab & H & Sk & Low & Gap & (B & BoEnd & (base & Q & Fits & Hi) & Fields) & Rows) Run.
unfold heap_ptr_at in H;rewrite H in Q;injection Q as <-.
destruct(heap_alloc_return _ _ _ _ C N Run)as(p & Ptr & Grow & Limit & Out & Mem & G).
rewrite H in Ptr;injection Ptr as <-;set(stop:=heap_next hp(n2w 8))in *.
specialize(Grow Hi);destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split]].
+ exists stop;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
+ intros off value V;destruct(Fields _ _ V)as(Size & D & W);split;[exact Size|split;[rewrite Dom;exact D|unfold gas_cell in *;now rewrite Mem]].
- apply(enlarge_block_cap fin hp stop bs tab _);[|lia].
apply(block_middle_frame s fin hp bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem].
Qed.
End Qz2a12.

Module Qz2a13.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd0b Qzd33 Qzd18 Qz9d2 Qzd08 Qzd16 Qzd15 Qzd30 Qza07 Qza08.
Import Qzd34 Qz2a11 Qz2a10 Qzd6a Qz2a12 Qz1488.
Theorem checked_forward_output input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_checked_system_transaction)sys ->
follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->
lower<=clock wrapper ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordered_request_output sys bo arr idx ->request_output_state wrapper bo arr idx.
Proof.
intros D start Root Path Cut U P Tab.
destruct(checked_after_code_output input ctxt s0 k sys wrapper lower bo arr idx D Root Path Cut U P Tab)as(ready & hp & At & Route & St & H & Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1(path_mapped _ _ _ _ M Root)) _ _ At)as C.
destruct Route as(p & mid & [= <-] & Step & q & after & [= <-] & Entry & _ & ->).
change(child_run(Seq checked_code_guard checked_alloc)ready checked_alloc mid)in Step;inversion Step;subst.
match goal with H:evaluate(checked_code_guard,_)=(None,_) |- _=>apply falling_code_guard in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]checked_forward) ready checked_forward wrapper)in Entry.
inversion Entry;subst;match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as <-.
all:assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity);
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
change(evaluate(function_body guestFn_alloc,en)=(Some(panSem.Return rv),fin)) in Run;
assert(Se:request_output_state en bo arr idx)by(exact(request_output_same ready en bo arr idx eq_refl eq_refl eq_refl eq_refl (proj1 St)));
pose proof(small_allocate_request_output en fin bo arr idx rv C eq_refl Se Run)as Last;
exact(request_output_same fin _ bo arr idx eq_refl eq_refl eq_refl eq_refl Last) end.
Qed.
End Qz2a13.

Module Qz2a14.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz505 Qza1 Qz489 Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Import Qzb4 Qz1006 Qz1855 Qz78e.
Import Qz2a08 Qz14c9 Qz7b1 Qz7d9 Qzffd.
Import Qz350 Qz50f Qze80 Qz9cb Qze7d Qz4b6 Qz351 Qz509 Qz2be Qz9b0 Qz5d5 Qz2222.
Import Qz250 Qz9aa Qzc41 Qza14 Qz2a09 Qz188d Qz10d5 Qz822 Qz2c1 Qz311 Qz24e.
Import Qz29fe Qz7b0 Qz7af Qza0 Qzc7.
Import Qz168d Qzd9b Qz4b2 Qz1008.

Import Qz1e3.

(* system_route_descriptor_word with the route and the incorporation reached inside one system body run. *)
Theorem system_route_descriptor_word_local {F}(start sys w t:state 64 F) lower (req a msg:word 64) rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->w2n a+8<=w2n req ->
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w ->allocated_through(w2n req)(globals w) ->has_word w(strlit "m")msg ->
evaluate(system_route,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,state_frame en=state_frame w ->reached(function_body guestFn_process_unchecked_system_transaction)sys message_wrapper en ->reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
(forall en z out,state_frame en=state_frame w ->forall u v,reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->w2n req<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a) ->
memory t a=memory w a.
Proof.
intros M B U P Small Sys RootL Name Msg Run Time Wrapper Merge.
pose proof(reached_trans _ _ _ _ _ _ Sys RootL)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
change(reached Qz15.entry_call start system_out_bind w)in Root.
change(reached(function_body guestFn_process_unchecked_system_transaction)sys system_out_bind w)in RootL.
change(evaluate(system_out_bind,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)by(vm_compute;reflexivity).
pose proof(system_message_target start w msg lower M B Root U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Msg)as(ptr & Good & Region & Field).
rewrite Binding in Root,RootL,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ RootL Run)as(vs & body & ls & rt & val & z & last & Args & Look & En & Call & Post & Tail & Frame & Clock).
destruct route_callers as(_ & _ & _ & _ & Fn & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Arg:has_word(set_locals ls(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look];reflexivity. }
set(en:=set_locals ls(dec_clock w))in *.
destruct(message_buffer_allocated en z val C Call)as(out & -> & Heap & Room).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in *.
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Suffix).
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Here:reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite system_incorporate_shape in Suffix.
destruct(returning_sequence system_incorporate_call _ _ _ _ eq_refl Suffix)as(v & Inc & Mark).
assert(AtMark:reached(function_body guestFn_process_unchecked_system_transaction)sys system_mark_dec v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct Name as(h & H & Rm & Cap).
change(heap_ptr_at w out)in Heap;unfold heap_ptr_at in Heap;rewrite H in Heap;injection Heap as ->.
assert(O:has_word u(strlit "out")out)by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:has_word v(strlit "out")out).
{ destruct(ordinary_call_exit _ _ _ _ _ Inc Logic.I)as(x & q & l & sh & value & end_ & _ & _ & _ & _ & ->);exact O. }
assert(Older:w2n a+8<=w2n out).
{ lia. }
pose proof(system_mark_return_preserves_earlier start v last lower out _ rv M B U P(reached_trans _ _ _ _ _ _ Sys AtMark)Ov Older ltac:(lia) Mark)as Clean.
change(memory t a=memory w a).
rewrite(f_equal (fun s=>memory s a) Frame : memory t a=memory last a),Clean.
rewrite(Merge en z out eq_refl u v(reached_trans _ _ _ _ _ _ Sys En)Call Here eq_refl eq_refl eq_refl O Rm Inc ltac:(lia)).
apply(system_wrapper_process_word en z out a msg ptr (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys En)) Arg Region Field Good Call Older).
- specialize(Room ltac:(change(w2n out<=w2n heap_limit)in Cap;change(w2n out<=w2n heap_limit);exact Cap));change(w2n out+96<=18446744073709551616);unfold scratchStart in Room;lia.
- exact(Wrapper en z out eq_refl En (reached_trans _ _ _ _ _ _ Sys En)Call Tz Rm).
Qed.
End Qz2a14.

Module Qz2a15.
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
Import Qzd72 Qza0.
Import Qza01.
Import Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.

Import Qzd78 Qzd73 Qzd71 Qzc44 Qzd81 Qzc45 Qz9e1 Qz849 Qzd77 Qzcf9 Qzcfb Qzcfa Qz87a Qz87e Qz7ca Qze5e Qzf12 Qz819 Qza0c Qz3c6.
Import alignment.
Import Qzd7e Qzd76.


Import Qzcf8.


Import Qz350.
Import Qz9f1 Qz7b0 Qz7af Qz250 Qz348.
Import Qz1008.
Import Qz2a09 Qze7d Qze80 Qz2222.
Import Qza01.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qz7d2.
Import Qzd10.
Import Qz9cd Qz818 Qz81b.
Import Qzf12 Qzd8d Qz989 Qz9a9.
Import Qz2a0b Qzdff Qz81e.
Import Qz17ea Qzd7d Qzd80.
Import Qz9d2 Qz2a13 Qzd6a Qz2a10 Qzd81 Qza0f.
Import Qzd6f Qzd04.
Import Qz2a0a Qzafd.
Import Qz2a0c.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2a0d Qz1e33.

Import Qz2a14.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* ext_tail_word with body-local incorporation callbacks. *)
Theorem ext_tail_word_local input ctxt s0 k sys ready last lower bo(a:word 64)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start body sys ->reached body sys system_ext_tail ready ->
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo) ->w2n a+8<=w2n bo+72 ->
(forall w,reached body sys system_route w ->
(forall en z out,state_frame en=state_frame w ->reached(function_body guestFn_process_unchecked_system_transaction)sys message_wrapper en ->reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\
(forall en z out,state_frame en=state_frame w ->forall u v,reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached body sys system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a)) ->
memory last a=memory ready a.
Proof.
intros D start Pr Sv Sys R Tail Tlast Name Small Cbs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
pose proof(evaluate_clock _ _ _ _ Tail)as Tready.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Root.
destruct(block_record_at_observer system_environment_start system_ext_tail start ready lower system_environment_after_record M B Pr Sv Root ltac:(lia))
as(b0 & h & Hb & H & Gap & Hi);rewrite Name in Hb;injection Hb as <-.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready last rv returning_system_constructor_path Tail)
as(w & finish & Way & Eval & Memory & Time).
destruct(environment_memory_at_wrapper sys ready w h(path_mapped _ _ _ _ M Sys)(path_mapped _ _ _ _ M Root)H Hi R Way)
as(msg & Msg & Low & Alloc & Earlier).
pose proof(reached_trans _ _ _ _ _ _ R(route_reaches _ _ _ _ _ Way))as W.
assert(Safe:w2n a+8<=w2n h)by(pose proof(w2n_lt h);lia).
rewrite(f_equal(@memory _ _)Memory:memory last=memory finish).
transitivity(memory w a);[|exact(Earlier a Safe)].
destruct(Cbs w W)as(Pm & Inc).
apply(system_route_descriptor_word_local start sys w finish lower msg a msg rv M B Pr Sv ltac:(lia)Sys W Alloc Msg Eval ltac:(lia)).
- intros en z out Same Actual Visit Call Cut Older;exact(Pm en z out Same Actual Visit Call Cut msg ltac:(lia) Older).
- intros en z out Same u v Visit Call Here Mem G Cl Out Older Inc0 Cut;exact(Inc en z out Same u v Visit Call Here Mem G Cl Out msg ltac:(lia) Older Inc0 Cut).
Qed.
End Qz2a15.

Module Qz2a16.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Definition leads_to_forward {F} ds p:=forall(s sys:state 64 F),mapped s ->reached p s sysbody sys ->
exists w,follows_route ds p s checked_forward w /\reached checked_forward w sysbody sys.
Lemma forward_done {F}:@leads_to_forward F [] checked_forward.
Proof. intros s sys M R;exists s;exact(conj(conj eq_refl eq_refl) R). Qed.
Lemma forward_sequence {F}ds p q:Seq p q<>sysbody ->excludes_site system_body_marker outside_system p=true ->
@leads_to_forward F ds q ->@leads_to_forward F(seq_second::ds)(Seq p q).
Proof.
intros Diff No Next s sys M R;destruct(skip_excluded_system_prefix s sys p q Diff No M R)as(u & Run & Rest & At).
destruct(Next u sys (path_mapped _ _ _ _ M At) Rest)as(w & Way & Last).
exists w;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Run|exact Way]]|exact Last].
Qed.
Lemma forward_binding {F}ds name sh f args q:outside_system f=true ->
@leads_to_forward F ds q ->@leads_to_forward F(binding_tail::ds)(DecCall name sh f args q).
Proof.
intros Allowed Next s sys M R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body system_body_marker outside_system (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) H Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) p (set_locals ls(dec_clock s)) _ _ (proj1 M) No Rest)as Bad;discriminate Bad.
- lazymatch type of Rest with reached ?body ?st _ _=>destruct(Next st sys (path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ (reached_root _ s) E)) Rest)as(w & Way & Last);
exists w;split;[exists body,st;exact(conj eq_refl(conj E Way))|exact Last]end.
Qed.
Lemma checked_forward_route {F}:@leads_to_forward F forward_path checked_body.
Proof.
apply forward_sequence;[discriminate|reflexivity|].
apply forward_binding;[reflexivity|].
apply forward_sequence;[discriminate|reflexivity|].
apply forward_binding;[reflexivity|apply forward_done].
Qed.
Definition after_forward:=match checked_forward with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qz2a16.

Module Qz2a17.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qz171 Qz8a Qz8e7 Qz2a16.
Definition returns_through_forward {F} ds p:=forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->
exists w z,follows_route ds p s checked_forward w /\evaluate(checked_forward,w)=(Some(panSem.Return v),z) /\
state_frame t=state_frame z /\clock t=clock z.
Lemma returns_forward_done {F}:@returns_through_forward F [] checked_forward.
Proof. intros s t v Run;exists s,t;exact(conj(conj eq_refl eq_refl)(conj Run(conj eq_refl eq_refl))). Qed.
Lemma returns_forward_seq {F} p q ds:falls_through p=true ->@returns_through_forward F ds q ->
@returns_through_forward F(seq_second::ds)(Seq p q).
Proof.
intros Fall IH s t v Run;destruct(returning_sequence p q s t v Fall Run)as(u & Pre & Next).
destruct(IH _ _ _ Next)as(w & z & Way & Out & Frame & Credit).
exists w,z;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Way]]|auto].
Qed.
Lemma returns_forward_bind {F} k sh f args q ds:@returns_through_forward F ds q ->
@returns_through_forward F(binding_tail::ds)(DecCall k sh f args q).
Proof.
intros IH s t v Run;destruct(returning_binding_route k sh f args q s t v Run)as(u & last & E & Tail & ->).
destruct(IH _ _ _ Tail)as(w & z & Way & Out & Frame & Credit).
exists w,z;split;[exists q,u;exact(conj eq_refl(conj E Way))|exact(conj Out(conj Frame Credit))].
Qed.
Lemma returning_throw_guard {F} g eid arg q (s t:state 64 F)v:
evaluate(Seq(If g(Raise eid arg)Skip)q,s)=(Some(panSem.Return v),t) ->
evaluate(If g(Raise eid arg)Skip,s)=(None,s) /\ evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _).
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s arg);try discriminate;destruct(_ && _)%bool;discriminate.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];auto.
Qed.
Lemma returns_forward_guard {F}g eid arg q ds:@returns_through_forward F ds q ->
@returns_through_forward F(seq_second::ds)(Seq(If g(Raise eid arg)Skip)q).
Proof.
intros IH s t v Run;destruct(returning_throw_guard _ _ _ _ _ _ _ Run)as(G & Tail).
destruct(IH _ _ _ Tail)as(w & z & Way & Body & Fr & Time);exists w,z;split;[exists q,s;split;[reflexivity|split;[apply seq_right_run;exact G|exact Way]]|auto].
Qed.
Lemma returned_checked_route {F}:@returns_through_forward F forward_path checked_body.
Proof.
apply returns_forward_seq;[reflexivity|apply returns_forward_bind].
apply returns_forward_guard,returns_forward_bind,returns_forward_done.
Qed.
End Qz2a17.

Module Qz2a18.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qz171 Qz8a Qz8e7 Qz2a16.
Import Qz2a17 Qz2a10 Qzd6a Qzd6f Qzd3c Qzd04 Qzd39.
Lemma forwarded_return_has_entry {F}(start s t:state 64 F)lower v:
mapped start ->reached Qz15.entry_call start checked_forward s ->
evaluate(checked_forward,s)=(Some(panSem.Return v),t) ->lower<=clock t ->exists en,reached checked_forward s sysbody en /\lower<=clock en.
Proof.
intros M At Run Cut;pose proof(path_mapped _ _ _ _ M At)as Ms.
change checked_forward with(DecCall(strlit "out") One (strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]after_forward:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(after_forward,?st)]=>set(cont:=st)in * end.
destruct(evaluate(after_forward,cont))as[o last]eqn:Post;injection Run as -> <-.
assert(Active:reached Qz15.entry_call start sysbody en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]).
destruct(returning_throw_guard _ _ _ (panLang.Return(Var Local(strlit "out"))) cont last v Post)as(_ & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
change(lower<=clock z)in Cut.
exists en;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|pose proof(evaluate_clock _ _ _ _ Body);lia].
Qed.
Lemma checked_order_from_forwarded input ctxt s0 k entry w z v bo arr idx lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start checked_body entry ->follows_route forward_path checked_body entry checked_forward w ->
evaluate(checked_forward,w)=(Some(panSem.Return v),z) ->lower<=clock z ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
request_output_state entry bo arr idx ->ordered_request_output entry bo arr idx.
Proof.
intros D start Site Way Run Cut U P State;split;[exact State|intros buf bs Key Bs].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(route_reaches _ _ _ _ _ Way)as W.
destruct(forwarded_return_has_entry start w z lower v M (reached_trans _ _ _ _ _ _ Site W)Run Cut)as(en & At & Time).
pose proof(reached_trans _ _ _ _ _ _ W At)as Path.
destruct(initialized_key_before_block_output input ctxt s0 k en lower D(reached_trans _ _ _ _ _ _ Site Path)Time U P)as(key & b & blk & Sk & Bg & Order & Bl & Low).
destruct State as(hp & k0 & bs0 & tab & H & K0 & L & Gap & Fields & Rows).
pose proof(path_code _ _ (proj1 M) _ _ Site)as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_execution checked_body=true) Path)),(proj1 Fields)in Bg;injection Bg as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Keys & _).
rewrite(proj2(reached_keeps_key _ _ Keys _ _ _ _ C (eq_refl:keeps_key sk_key after_init_name checked_body=true)Path)),Key in Sk;injection Sk as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzd04.block_pointer_after_init) _ _ _ _ C (eq_refl:keeps_key(strlit "bs")after_init_name checked_body=true)Path)),Bs in Bl;injection Bl as <-;auto.
Qed.
End Qz2a18.

Module Qz2a19.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzcf9 Qzcf0 Qza1 Qza2 Qz2e3.
Import Qzcfa Qzcfb Qza0.

Import Qz9d2 Qz30c.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Definition request_unchecked_bind(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition request_bind_site:=List.hd panLang.Skip(guest_sites request_unchecked_bind checked_body).








Lemma request_forward_frame {F}(u sys:state 64 F):
code u=guest_table ->reached request_bind_site u sysbody sys ->state_frame sys=state_frame u.
Proof.
intros Cu Path.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
set(tail:=match request_bind_site with DecCall _ _ _ _ q=>q|_=>Skip end).
change(reached(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")
[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]tail)u sysbody sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst q.
pose proof(system_body_same_entry (set_locals ls(dec_clock u)) sys Cu Rest)as <-;reflexivity.
- exfalso;pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ Cu Edge) (eq_refl:excludes_site system_body_marker outside_system tail=true) Rest)as Bad;discriminate Bad.
Qed.
End Qz2a19.

Module Qz2a1a.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd0b Qzd33 Qzd18 Qz9d2 Qzd08 Qzd16 Qzd15 Qzd30 Qza07 Qza08.
Import Qzd34 Qz150d Qz14d4 Qzd71 Qz2a19 Qz2a16.
Local Abbreviation catalog:=prior_withdrawal_catalog.






Import Qz9aa Qzd18 Qz351 Qz2a19 Qz2a16.
Import extra.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Definition checked_ext_entry {F}(s e:state 64 F):=exists mid ls rt,
evaluate(Qz9ab.fresh_tx_call,s)=(None,mid) /\
Qz1d0.entry_call mid (strlit "ext_code_of") [Var Local(strlit "target")] ext ls rt /\
e=set_locals ls(dec_clock mid).
End Qz2a1a.

Module Qz2a1b.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza2d Qza2e Qza31 Qz9b Qz1a0 Qz8a Qz22.
Import Qzd61 Qzb39 Qz2c1 Qz96 Qzd16 Qza08 Qzd0b Qzb.
Import Qz1e2 Qzd62 Qz1bd Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qza07 Qzd08 Qzd09 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef Qzd68.
Import Qzd69 Qzd6a Qzd39.
Import Qz1488.
Definition request_count_at_most {F}(s:state 64 F)bo arr cap:=exists idx, w2n idx<=cap /\ request_output_state s bo arr idx.
Lemma guarded_append_count {F}(s t:state 64 F)bo arr cap g args:
let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in
mapped s ->cap<8 ->request_count_at_most s bo arr cap ->evaluate(If g call Skip,s)=(None,t) ->
request_count_at_most t bo arr(cap+1).
Proof.
intros call M Cap (idx & Bound & Rows) Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as <-;exists idx;split;[lia|exact Rows]].
unfold call in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(function_body guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(request_output_same s en bo arr idx eq_refl eq_refl eq_refl eq_refl Rows)as Before.
pose proof(request_output_append en z bo arr idx rv M Before ltac:(lia) Body)as After.
exists(idx+n2w 1)%w;split;[|exact(request_output_same z _ _ _ _ eq_refl eq_refl eq_refl eq_refl After)].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qz2a1b.

Module Qz2a1c.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qzd37 Qzaf.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz2a1b Qz1488.
Section CountedPath.
Context {F}(start:state 64 F)(lower:N)(bo arr:word 64).
Local Abbreviation root:=Qz15.entry_call.
Definition counted_statement cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
lower<=clock t ->request_count_at_most s bo arr cap ->request_count_at_most t bo arr next.
Definition counted_path_for (post:state 64 F->Prop) cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->
request_count_at_most s bo arr cap ->post sys.
Definition counted_path:=counted_path_for system_table_state.
Lemma counted_same (s t:state 64 F) cap:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
request_count_at_most s bo arr cap ->request_count_at_most t bo arr cap.
Proof. intros W G D B(i & Small & Out);exists i;split;[exact Small|exact(request_output_same s t _ _ _ W G D B Out)]. Qed.
Hypothesis M:mapped start.
Lemma counted_seq_for (post:state 64 F->Prop) cap next p q:Seq p q<>sysbody ->excludes_site system_body_marker outside_system p=true ->
counted_statement cap next p ->counted_path_for post next q ->counted_path_for post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(skip_excluded_system_prefix s sys p q Diff No (path_mapped _ _ _ _ M At) R)as(mid & Run & Sub & Next).
apply(Tail _ _ (reached_trans _ _ _ _ _ _ At Next) Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(path_clock_bound _ _ _ _ Sub);lia|exact T].
Qed.






Lemma counted_seq cap next p q:Seq p q<>sysbody ->excludes_site system_body_marker outside_system p=true ->
counted_statement cap next p ->counted_path next q ->counted_path cap(Seq p q).
Proof. exact(counted_seq_for system_table_state cap next p q). Qed.






End CountedPath.
End Qz2a1c.

Module Qz2a1d.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza2e Qza31 Qz9b Qz1a0 Qz22.
Import Qzd61 Qzb39 Qzd16 Qza08 Qzb.
Import Qz1e2 Qzd62 Qz1bd Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qza07 Qzd08 Qzd09 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef Qzd68.
Import Qzd69 Qzd6a Qza0b.
Import Qzd82 Qz96 Qz12c Qzd39 Qzd0b.
Import Qzdf1 Qza2d Qz19d Qz197 Qz8a Qz2c1 Qz1b8 Qzfe Qz13b Qz822.

Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition grow_deposit_amount:exp 64:=Op asm.Add[Panop Mul[var "dep_cap";Const(n2w 2)];Const(n2w 1024)].
Definition grow_deposit_body:prog 64:=Seq(copy_call(var "nd")(var "dep")(var "dep_n"))
(Seq(Assign Local(strlit "dep")(var "nd"))(Assign Local(strlit "dep_cap")grow_deposit_amount)).
Definition grow_deposit:=DecCall(strlit "nd")One(strlit "alloc")[grow_deposit_amount]grow_deposit_body.
Definition deposit_space {F}(root s:state 64 F)floor:=exists base used cap hp,
has_word s(strlit "dep")base /\has_word s(strlit "dep_n")used /\has_word s(strlit "dep_cap")cap /\
deposit_buffer_bounds floor base used cap hp /\deposit_heap_frame root s floor hp /\w2n(next_deposit_size used)<=w2n cap.
Lemma eval_grow_deposit {F}(s:state 64 F)cap:has_word s(strlit "dep_cap")cap ->
eval s grow_deposit_amount=Some(ValWord(next_deposit_capacity cap)).
Proof. intro C;unfold grow_deposit_amount;cbn[eval extra.OPT_MMAP];unfold has_word in C;rewrite C;
change(Some(ValWord((cap*n2w 2)+(n2w 1024+n2w 0))%w)=Some(ValWord(next_deposit_capacity cap)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma assign_deposit_value {F}(s t:state 64 F) key e v:
eval s e=Some v ->evaluate(Assign Local key e,s)=(None,t) ->t=set_var key v s.
Proof. intros V R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite V in R;destruct(is_valid_value _ _ _ _)in R;[injection R as <-;reflexivity|discriminate R]. Qed.
Theorem grow_deposit_space {F}(root s t:state 64 F)floor:mapped s ->deposit_loop_state root s floor ->
evaluate(grow_deposit,s)=(None,t) ->deposit_space root t floor.
Proof.
intros M(base & used & cap & hp & D & N & C & Bounds & Frame) Run.
pose proof Frame as(G & Words);assert(H:heap_ptr_at s hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(normal_allocate_binding s t _ _ _ _ hp M H (deposit_heap_bounded _ _ _ _ _ Bounds)(eval_grow_deposit s cap C) Run)
as(b & fin & Mb & L & Mem & Ptr & Grow & Hi & Tail & _ & _ & Gb & ->).
set(size:=next_deposit_capacity cap)in *;set(next:=heap_next hp size)in *.
destruct(deposit_bounds_grow _ _ _ _ _ next Bounds Grow Hi)as(Grown & Enough).
pose proof(deposit_frame_allocate root s b floor hp next Frame Gb Mem)as Fb.
destruct(seq_done _ _ _ _ Tail)as(u & Copy & Rest);destruct(seq_done _ _ _ _ Rest)as(v & SetDep & Install).
assert(Nd:has_word b(strlit "nd")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Nb:has_word b(strlit "dep_n")used)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact N).
assert(Cb:has_word b(strlit "dep_cap")cap)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact C).
pose proof Bounds as[Flo Used Fits Upper];change(w2n hp<=2952790016)in Upper.
destruct(Qz19d.copy_call_range b u (var "nd")(var "dep")(var "dep_n") hp (w2n used)(proj1 Mb) Nd ltac:(rewrite n2w_w2n;exact Nb)
ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Copy)as(Lu & Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ copy_globals_env (copy_call(var "nd")(var "dep")(var "dep_n"))eq_refl b u _ (proj1 Mb)Copy)).
pose proof(deposit_frame_write root b u floor next (w2n hp)(w2n used) Fb Gu ltac:(lia) Range)as Fu.
assert(Ud:has_word u(strlit "nd")hp)by(unfold has_word;rewrite Lu;exact Nd).
assert(Un:has_word u(strlit "dep_n")used)by(unfold has_word;rewrite Lu;exact Nb).
assert(Uc:has_word u(strlit "dep_cap")cap)by(unfold has_word;rewrite Lu;exact Cb).
pose proof(assign_deposit_value u v _ (var "nd") _ Ud SetDep)as ->.
pose proof(assign_deposit_value _ fin _ _ _ (eval_grow_deposit _ cap(bind_other u (strlit "dep")(ValWord hp)(strlit "dep_cap")cap ltac:(discriminate) Uc)) Install)as ->.
exists hp,used,size,next;split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|exact Un]]]|split;[apply leave_word;[discriminate|apply bind_same]|exact(conj Grown(conj Fu Enough))]]].
Qed.
End Qz2a1d.

Module Qz2a1e.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd5 Qz6f Qzeb Qzfb Qz119 Qz18d Qz199 Qz191 Qz19a Qz12c.
Import Qz1b8 Qz505 Qza1 Qz8e Qzc4 Qzdea Qz1d0 Qz1dd Qzb0 Qz197 Qz9b Qza0.
Import Qz1a0 Qz679 Qz2e9 Qz5d6 Qz822 Qz2c1 Qza27 Qz148a Qz1489 Qz13b Qzfe.
Lemma release_saved_deposit_mark {F}(s t:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->has_word s(strlit "mark")hp ->
evaluate(release_payload_mark,s)=(None,t) ->memory_globals t=memory_globals s /\locals t=locals s.
Proof.
intros C Hp Mark Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "mark")]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "mark"))=Some(ValWord hp))in Mark;rewrite Mark in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(m & E & Arg & ->);injection E as <-.
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(Var Local(strlit "m"))) _ _ _ _ eq_refl Body)as(u & Store & Ret).
rewrite(return_zero_state _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body eval lookup_kvar set_locals locals]in Store;rewrite Arg in Store.
destruct(is_valid_value _ _ _ _)in Store;[injection Store as <-|discriminate Store].
assert(G:globals s |+(strlit "heap_ptr",ValWord hp)=globals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|Ne];[subst x;symmetry;exact Hp|reflexivity]. }
split;[unfold memory_globals;cbn[set_locals set_global empty_locals set_globals globals memory dec_clock set_clock];rewrite G;reflexivity|reflexivity].
Qed.
Lemma deposit_phase_release q:deposit_phase q ->deposit_phase(Seq release_payload_mark q).
Proof.
intros Next F s t hp out rv C H K O Room Run.
destruct(returning_sequence release_payload_mark q s t rv eq_refl Run)as(u & Release & Tail).
destruct(release_saved_deposit_mark s u hp C H K Release)as(Data & L).
apply(deposit_effect_transport s t u t out Data eq_refl);apply(Next F u t hp out rv (eq_trans(evaluate_code_invariant _ _ _ _ Release)C)).
- unfold heap_ptr_at;rewrite(f_equal snd Data:globals u=globals s);exact H.
- unfold has_word;rewrite L;exact K.
- unfold has_word;rewrite L;exact O.
- exact Room.
- exact Tail.
Qed.
End Qz2a1e.

Module Qz2a1f.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd5 Qz6f Qzeb Qzfb Qz119 Qz18d Qz199 Qz191 Qz19a Qz12c.
Import Qz1b8 Qz505 Qza1 Qz8e Qzc4 Qzdea Qz1d0 Qz1dd Qz9b Qza0.
Import Qz1a0 Qz679 Qz2e9 Qz5d6 Qz822 Qz2c1 Qz148a Qz1489 Qz13b Qzfe.
Import Qz2a1e Qz2a17 Qzb0 Qza27 Qz197.
Definition deposit_after_mark:=match function_body guestFn_extract_deposit_data with
|Seq _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
Lemma deposit_copy_phase:deposit_phase(deposit_copies deposit_chunks).
Proof.
intros F s t hp out rv C Hp K O Room Run;split.
- exact(globals_check_sound _ copy_globals_env (deposit_copies deposit_chunks) eq_refl s t _ C Run).
- apply(deposit_copies_frame deposit_chunks s t out rv);try assumption;repeat constructor;cbn;lia.
Qed.
Lemma deposit_after_mark_phase:deposit_phase deposit_after_mark.
Proof.
unfold deposit_after_mark;cbn[function_body guestFn_extract_deposit_data body].
repeat first[exact deposit_copy_phase |apply deposit_phase_release |apply deposit_phase_seq;[vm_compute;reflexivity|reflexivity|reflexivity|] |
apply deposit_phase_dec;[discriminate|discriminate|] |apply deposit_phase_bind;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
Theorem extract_deposit_frame {F}(s t:state 64 F)hp out rv:
code s=guest_table ->heap_ptr_at s hp ->has_word s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(function_body guestFn_extract_deposit_data,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Proof.
intros C H O Room Run.
change(function_body guestFn_extract_deposit_data)with(Seq(If(Cmp NotEqual(Var Local(strlit "n"))(Const(n2w 576)))(Raise(strlit "BlockErr")(Const(n2w 60)))Skip)
(DecCall(strlit "mark")One(strlit "heap_mark")[]deposit_after_mark))in Run.
destruct(returning_throw_guard _ _ _ _ _ _ _ Run)as(_ & Tail).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & v & z & last & Args & Look & Call & Body & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
rewrite evaluate_eqn in Call;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?en)=_=>apply(deposit_effect_transport s _ en last out eq_refl eq_refl);
apply(deposit_after_mark_phase F en last hp out rv C H);[apply bind_same| |exact Room|exact Body]end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O.
Qed.
End Qz2a1f.

Module Qz2a20.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza2e Qza31 Qz9b Qz1a0 Qz22.
Import Qzd61 Qzb39 Qzd16 Qza08 Qzb.
Import Qz1e2 Qzd62 Qz1bd Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qza07 Qzd08 Qzd09 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef Qzd68.
Import Qzd69 Qzd6a Qza0b.
Import Qzd82 Qz96 Qz12c Qzd39 Qzd0b.
Import Qzdf1 Qza2d Qz19d Qz197 Qz8a Qz2c1 Qzfe Qz13b Qz822.

Import Qz148a.
Import Qz5f2 Qz5cd Qz489 Qza1 Qz505 Qz8e Qza27 Qza2d Qz8a Qzdf1 Qz197 Qz1dd Qz1e3.
Definition deposit_keys:=map strlit["dep";"dep_n";"dep_cap"].
Definition deposit_body_safe(p:prog 64):=forall F(root s t:state 64 F)floor,mapped s ->deposit_loop_state root s floor ->evaluate(p,s)=(None,t) ->deposit_loop_state root t floor.
Lemma loop_state_same {F}(root s t:state 64 F)floor:
memory_globals t=memory_globals s ->
(forall k,List.In k deposit_keys ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->
deposit_loop_state root s floor ->deposit_loop_state root t floor.
Proof.
intros Eq Loc(base & used & cap & hp & D & N & C & Bounds & G & W);injection Eq as Mt Gt.
exists base,used,cap,hp;split;[unfold has_word;rewrite Loc by(cbv;auto);exact D|split;[unfold has_word;rewrite Loc by(cbv;auto);exact N|split;[unfold has_word;rewrite Loc by(cbv;auto);exact C|split;[exact Bounds|split;[congruence|intros a A;rewrite Mt;exact(W a A)]]]]].
Qed.
Lemma deposit_state_read p:arithmetic_read_only(arithmetic_reader 8)p=true ->
forallb(fun k=>framed k p)deposit_keys=true ->deposit_body_safe p.
Proof.
intros Check Names F root s t floor M Inv Run;apply(loop_state_same root s t floor (arithmetic_read_only_sound _ (arithmetic_reader_sound 8)p Check s t _ (proj1 M)Run));[|exact Inv].
intros k In;pose proof(proj1(forallb_forall _ _)Names k In)as Frame;exact(framed_sound _ _ Frame s t _ Run Logic.I).
Qed.
Lemma deposit_state_seq p q:deposit_body_safe p ->deposit_body_safe q ->deposit_body_safe(Seq p q).
Proof. intros P Q F root s t floor M I Run;destruct(seq_done _ _ _ _ Run)as(u & A & B);exact(Q F root u t floor(mapped_preserved _ _ _ _ A M)(P F root s u floor M I A)B). Qed.
Lemma deposit_state_if g p q:deposit_body_safe p ->deposit_body_safe q ->deposit_body_safe(If g p q).
Proof. intros P Q F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|];try discriminate Run;destruct(negb _);[exact(P F root s t floor M I Run)|exact(Q F root s t floor M I Run)]. Qed.
Lemma deposit_state_while g p:ordinary_with_bytes p=true ->deposit_body_safe p ->deposit_body_safe(While g p).
Proof.
intros Safe Body F root s t floor M I Run.
apply(proj2(normal_while_invariant (fun st=>mapped st /\deposit_loop_state root st floor)g p Safe
(fun st X=>conj(proj1 X)(loop_state_same root st(dec_clock st)floor eq_refl (fun _ _=>eq_refl)(proj2 X))) (fun a b X Ev=>conj(mapped_preserved _ _ _ _ Ev(proj1 X))(Body F root a b floor(proj1 X)(proj2 X)Ev)) s t(conj M I) Run)).
Qed.
Lemma deposit_state_dec key sh e p:~List.In key deposit_keys ->deposit_body_safe p ->deposit_body_safe(Dec key sh e p).
Proof.
intros Fresh P F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|];[|discriminate Run];destruct(bool_decide _)eqn:Sh;[|discriminate Run].
destruct(evaluate(p,_))as[r u]eqn:Body;injection Run as -> <-.
assert(Pre:deposit_loop_state root(set_var key v s)floor).
{ apply(loop_state_same root s (set_var key v s) floor eq_refl);[|exact I];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
apply(loop_state_same root u (leave_local s u key) floor eq_refl);[|exact(P F root (set_var key v s) u floor M Pre Body)].
intros k K;unfold leave_local;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End Qz2a20.

Module Qz2a21.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza2e Qza31 Qz9b Qz1a0 Qz22.
Import Qzd61 Qzb39 Qzd16 Qza08 Qzb.
Import Qz1e2 Qzd62 Qz1bd Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qza07 Qzd08 Qzd09 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef Qzd68.
Import Qzd69 Qzd6a Qza0b.
Import Qzd82 Qz96 Qz12c Qzd39 Qzd0b.
Import Qzdf1 Qza2d Qz19d Qz197 Qz8a Qz2c1 Qzfe Qz13b Qz822.

Import Qz2a1d Qz2a1f Qz148a.
Import Qz5f2 Qza1 Qz505 Qz8e Qza27 Qza2d Qz8a Qzdf1 Qz197 Qz1dd Qz1e3.
Import Qz2a20 Qz5cd.
Lemma deposit_state_bind key sh f args p:~List.In key deposit_keys ->arithmetic_reader 8 f=true ->
deposit_body_safe p ->deposit_body_safe(DecCall key sh f args p).
Proof.
intros Fresh Check P F root s t floor M I Run;destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Call & Tail & ->).
rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 8 f Check vs pc ls rt Look (set_locals ls(dec_clock s)) z _ (proj1 M) Call)as Eq.
set(mid:=set_var key v(set_locals(locals s)z))in *.
assert(Pre:deposit_loop_state root mid floor).
{ apply(loop_state_same root s mid floor Eq);[|exact I];intros k K;unfold mid,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Mm:mapped mid)by(exact(mapped_preserved _ _ _ _ Call M)).
pose proof(P F root mid last floor Mm Pre Tail)as Res.
apply(loop_state_same root last (leave_local s last key) floor eq_refl);[|exact Res];intros k K;unfold leave_local;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End Qz2a21.

Module Qz2a22.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza2e Qza31 Qz9b Qz1a0 Qz22.
Import Qzd61 Qzb39 Qzd16 Qza08 Qzb.
Import Qz1e2 Qzd62 Qz1bd Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qza07 Qzd08 Qzd09 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef Qzd68.
Import Qzd69 Qzd6a Qza0b.
Import Qzd82 Qz96 Qz12c Qzd39 Qzd0b.
Import Qzdf1 Qza2d Qz19d Qz197 Qz8a Qz2c1 Qzfe Qz13b Qz822.

Import lemmas.
Import Qz2a1d Qz2a1f Qz148a.
Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition deposit_need:exp 64:=Op asm.Add[var "dep_n";Const(n2w 192)].
Definition deposit_guard:exp 64:=Cmp asm.Lower(var "dep_cap")deposit_need.
Definition ensure_deposit_space:=If deposit_guard grow_deposit Skip.
Definition extract_call data n:prog 64:=panLang.Call(Some(None,None))(strlit "extract_deposit_data")
[data;n;Op asm.Add[var "dep";var "dep_n"]].
Definition add_deposit data n:=Seq(extract_call data n)(Assign Local(strlit "dep_n")deposit_need).
Lemma eval_deposit_need {F}(s:state 64 F)used:has_word s(strlit "dep_n")used ->eval s deposit_need=Some(ValWord(next_deposit_size used)).
Proof. intro H;unfold deposit_need;cbn[eval extra.OPT_MMAP];unfold has_word in H;rewrite H;change(Some(ValWord(used+(n2w 192+n2w 0))%w)=Some(ValWord(next_deposit_size used)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma ensured_deposit_space {F}(root s t:state 64 F)floor:mapped s ->deposit_loop_state root s floor ->
evaluate(ensure_deposit_space,s)=(None,t) ->deposit_space root t floor.
Proof.
intros M Inv Run;pose proof Inv as(base & used & cap & hp & D & N & Cap & B & Fr).
unfold ensure_deposit_space in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Eval:eval s deposit_guard=Some(ValWord(if w2n cap<?w2n(next_deposit_size used) then n2w 1 else n2w 0))).
{ unfold deposit_guard;cbn[eval];rewrite(eval_deposit_need s used N);change(FLOOKUP(locals s)(strlit "dep_cap")=Some(ValWord cap))in Cap;rewrite Cap.
cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;destruct(w2n cap<?w2n(next_deposit_size used));reflexivity. }
rewrite Eval in Run;destruct(w2n cap<?w2n(next_deposit_size used))eqn:Less.
- change(evaluate(grow_deposit,s)=(None,t))in Run;exact(grow_deposit_space root s t floor M Inv Run).
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply N.ltb_ge in Less;exists base,used,cap,hp;auto 7.
Qed.
Theorem add_deposit_output {F}(root s t:state 64 F)floor data n:
mapped s ->deposit_space root s floor ->evaluate(add_deposit data n,s)=(None,t) ->deposit_loop_state root t floor.
Proof.
intros M(base & used & cap & hp & D & N & Cap & Bounds & Fr & Enough) Run;destruct(seq_done _ _ _ _ Run)as(u & Extract & AssignN).
pose proof(deposit_bounds_append _ _ _ _ _ Bounds Enough)as(Addr & Flo & Fits & Inc).
assert(Dst:eval s(Op asm.Add[var "dep";var "dep_n"])=Some(ValWord(base+used)%w)).
{ cbn[eval extra.OPT_MMAP];unfold has_word in D,N;rewrite D,N;change(Some(ValWord(base+(used+n2w 0))%w)=Some(ValWord(base+used)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(ordinary_call_exit _ _ _ _ _ Extract Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[data;n;Op asm.Add[var "dep";var "dep_n"]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s data), (eval s n)in Args;try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extract_deposit_data")=Some([(strlit "data",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_extract_deposit_data,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Eout:has_word entry(strlit "out")(base+used)%w)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(H:heap_ptr_at entry hp)by(change(heap_ptr_at s hp);unfold heap_ptr_at;rewrite(proj1 Fr),FLOOKUP_UPDATE;reflexivity).
destruct(extract_deposit_frame entry z hp (base+used)%w rv (proj1 M) H Eout ltac:(pose proof(w2n_lt hp);lia) Body)as(G & W).
pose proof(deposit_frame_write root s z floor hp _ 192 Fr G Flo W)as Fz.
lazymatch type of AssignN with evaluate(_,?u)=_=>pose proof(assign_deposit_value u t _ _ _ (eval_deposit_need u used N) AssignN)as -> end.
exists base,(next_deposit_size used),cap,hp;split;[apply bind_other;[discriminate|exact D]|split;[apply bind_same|split;[apply bind_other;[discriminate|exact Cap]|exact(conj Inc Fz)]]].
Qed.
End Qz2a22.

Module Qz2a23.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza2e Qza31 Qz9b Qz1a0 Qz22.
Import Qzd61 Qzb39 Qzd16 Qza08 Qzb.
Import Qz1e2 Qzd62 Qz1bd Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qza07 Qzd08 Qzd09 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef Qzd68.
Import Qzd69 Qzd6a Qza0b.
Import Qzd82 Qz96 Qz12c Qzd39 Qzd0b.
Import Qzdf1 Qza2d Qz19d Qz197 Qz8a Qz2c1 Qzfe Qz13b Qz822.

Import Qz2a1d Qz2a1f Qz148a.
Import Qz5f2 Qza1 Qz505 Qz8e Qza27 Qza2d Qz8a Qzdf1 Qz197 Qz1dd Qz1e3.
Import Qz2a20 Qz5cd.
Import Qz2a21 Qz2a22 Qzd38.
Lemma one_deposit_safe data n:deposit_body_safe(Seq ensure_deposit_space(add_deposit data n)).
Proof.
intros F root s t floor M Inv Run;destruct(seq_done _ _ _ _ Run)as(u & Check & Add).
exact(add_deposit_output root u t floor data n(mapped_preserved _ _ _ _ Check M)(ensured_deposit_space root s u floor M Inv Check) Add).
Qed.
Theorem deposit_collection_safe:deposit_body_safe Qzd38.request_loop.
Proof.
unfold Qzd38.request_loop;cbn[Qz1d5.declaration_named function_body guestFn_process_general_purpose_requests body].
repeat first[apply one_deposit_safe | apply deposit_state_read;[vm_compute;reflexivity|reflexivity] |
apply deposit_state_while;[reflexivity|] | apply deposit_state_seq | apply deposit_state_if | apply deposit_state_dec;[cbv;intuition discriminate|] |
apply deposit_state_bind;[cbv;intuition discriminate|vm_compute;reflexivity|]].
Qed.
End Qz2a23.

Module Qz2a24.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qzd37 Qzaf.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qzd38 Qz2a17 Qz2a16 Qzd37 Qzaf.
Import Qz2a1c Qz2a1b Qz2a12 Qz1488 Qzd6a.
Import Qz1d5.
Definition after_deposit_loop:=match declaration_named(strlit "i")request_body with Some(Dec _ _ _ (Seq _ q))=>q|_=>Skip end.
End Qz2a24.

Module Qz2a25.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qzd37 Qzaf.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qzd38 Qz2a17 Qz2a16 Qzd37 Qzaf.
Import Qz2a1c Qz2a1b Qz2a12 Qz1488 Qzd6a.
Import Qz2a24 Qz2a20 Qzdf1 Qzd82 Qzd3a Qzce6 Qz1a0 Qz197 Qzd39.
Definition deposit_loop_seq:=Seq Qzd38.request_loop after_deposit_loop.
Definition deposit_locals_init:prog 64:=Dec(strlit "dep_n")One(Const(n2w 0))(Dec(strlit "dep_cap")One(Const(n2w 0))(Dec(strlit "i")One(Const(n2w 0))deposit_loop_seq)).
Lemma zero_decl_to_system {F}key q(s sys:state 64 F):
reached(Dec key One(Const(n2w 0))q)s sysbody sys ->
let t:=set_var key(ValWord(n2w 0))s in reached(Dec key One(Const(n2w 0))q)s q t /\reached q t sysbody sys.
Proof.
intros R t;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & E & Next)];[discriminate Bad|];inversion E;subst.
repeat match goal with H:eval _ _=Some ?v |- _=>progress cbn[eval]in H;injection H as <- end.
split;[eapply reached_child;[apply reached_root|exact E]|exact Next].
Qed.
End Qz2a25.

Module Qz2a26.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qzd37 Qzaf.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz2a1b Qz1488.
Section Invariant.
Context {F}(start:state 64 F)(lower:N)(I:state 64 F->N->Prop).
Local Abbreviation root:=Qz15.entry_call.
Hypothesis stable:forall (s t:state 64 F) cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->I s cap ->I t cap.
Definition invariant_statement cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
lower<=clock t ->I s cap ->I t next.
Definition invariant_path_for (post:state 64 F->Prop) cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->
I s cap ->post sys.
Hypothesis M:mapped start.
Lemma invariant_seq_for (post:state 64 F->Prop) cap next p q:Seq p q<>sysbody ->excludes_site system_body_marker outside_system p=true ->
invariant_statement cap next p ->invariant_path_for post next q ->invariant_path_for post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(skip_excluded_system_prefix s sys p q Diff No (path_mapped _ _ _ _ M At) R)as(mid & Run & Sub & Next).
apply(Tail _ _ (reached_trans _ _ _ _ _ _ At Next) Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(path_clock_bound _ _ _ _ Sub);lia|exact T].
Qed.


Lemma invariant_binding_for (post:state 64 F->Prop) cap k sh f args q ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->
invariant_path_for post cap body ->
(forall s ls outsh t rv,let en:=set_locals ls(dec_clock s) in reached root start(DecCall k sh f args q)s ->Qz1d0.entry_call s f args body ls outsh ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->I en cap ->I t cap) ->
invariant_path_for post cap q ->invariant_path_for post cap(DecCall k sh f args q).
Proof.
intros Fn Within Returned Tail s sys At R Cut T;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Next)];[discriminate Bad|].
inversion Edge;subst;match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof H as Ent;destruct H as(vs & Args & Look & NZ);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) Fn Look)as Eq;subst end.
- lazymatch type of Next with reached _ ?st _ _=>apply(Within st sys (reached_child _ _ _ _ _ _ At Edge) Next Cut);exact(stable s st cap eq_refl eq_refl eq_refl eq_refl T)end.
- lazymatch goal with Run:evaluate(body,?en)=(Some(panSem.Return ?rv),?t),N:reached _ ?st _ _ |- _=>
assert(Visit:reached root start body en)by(eapply reached_child;[exact At|eapply bound_run;exact Ent]);
pose proof(path_clock_bound _ _ _ _ Next)as Bound;change(clock sys<=clock t)in Bound;
pose proof(Returned s _ _ t rv At Ent Visit Run ltac:(lia) (stable s en cap eq_refl eq_refl eq_refl eq_refl T))as Out;
apply(Tail _ sys (reached_child _ _ _ _ _ _ At Edge) Next Cut);
exact(stable t st cap eq_refl eq_refl eq_refl eq_refl Out) end.
Qed.
Lemma invariant_excluded_for (post:state 64 F->Prop) cap p:excludes_site system_body_marker outside_system p=true ->invariant_path_for post cap p.
Proof. intros No s sys At R;pose proof(excluded_reach _ _ (proj1 header_excludes_system) p s _ _ (proj1(path_mapped _ _ _ _ M At)) No R)as Bad;discriminate Bad. Qed.
End Invariant.
End Qz2a26.

Module Qz2a27.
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

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Theorem request_append_catalog {F}(s t:state 64 F)bo arr pl rows n bs cell rv:
mapped s ->w2n pl+64<=w2n bo ->
(forall idx,journal_output_state s bo arr idx ->w2n idx<8) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M PlBefore Bound (Payload & (idx & Journal) & Index &
hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg) Run.
pose proof(proj1 Dir)as H;pose proof(Bound idx Journal)as Ix.
pose proof(journal_output_forget _ _ _ _ Journal)as Output.
pose proof Journal as(h & key & log & bs0 & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Out as(Bo & Width & (q & Q & Fit & Hi) & Fields);rewrite H in Q;injection Q as <-.
destruct(request_append_footprint s t hp bo arr idx rv M H Output Ix Run)as(top & Gl & Grow & Count & Frame).
pose proof(request_append_separate_words s t hp bo arr idx rv M H Output Ix Run)as Keep.
destruct(request_append_indexed_views s t bs pl rows n bo arr idx rv M (proj1 Payload) Journal Ix Index Run)as(NewIndex & Transport).
assert(Top:heap_ptr_at t top)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
- destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
assert(PlWords:forall a,contained_word pl 64 a ->memory t a=memory s a)
by(apply(Keep pl 64 ltac:(lia));unfold segment_apart;left;lia).
split;[now rewrite Gl,FLOOKUP_UPDATE|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;unfold gas_cell in *;rewrite PlWords;try assumption;
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exists(idx+n2w 1)%w;exact(journal_output_append s t bo arr idx rv M Journal Ix Run)|split;[exact NewIndex|]].
exists top,directory,parts,records,zones,keybuf,floor;split.
+ refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top ltac:(lia) (or_introl eq_refl) _ _).
* now rewrite Gl,FLOOKUP_UPDATE.
* intros base len Piece.
destruct(directory_piece_bounds s hp directory parts records zones Dir base len Piece)as(_ & _ & Last).
pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address base len Piece)as Begin.
apply(Keep base len Last);unfold segment_apart;right;lia.
+ split;[exact(Transport hp top parts records zones H Top Views)|].
split;[exact Address|split;[lia|split;[now rewrite Gl,FLOOKUP_UPDATE|auto]]].
Qed.

Import Qz2a1b Qzd6a Qz822 Qz1e2 Qzc7 Qz1488 Qz2a1c Qz1dd Qz1e3 Qza0.
Lemma counted_journal_index {F}(s:state 64 F)bo arr cap idx:
request_count_at_most s bo arr cap ->journal_output_state s bo arr idx ->w2n idx<=cap.
Proof.
intros(q & Bound & hp & key & bs & tab & H & Sk & Low & Gap & Out & Read) J.
destruct(journal_output_forget _ _ _ _ J)as(h & k & b & t & H' & Sk' & Low' & Gap' & Out' & Read').
destruct Out as(_ & _ & _ & Fields);destruct Out' as(_ & _ & _ & Fields').
destruct(Fields 64 q (or_intror(or_introl eq_refl)))as(_ & _ & Val).
destruct(Fields' 64 idx (or_intror(or_introl eq_refl)))as(_ & _ & Val').
rewrite Val in Val';injection Val' as <-;exact Bound.
Qed.
End Qz2a27.

Module Qz2a28.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qzd37 Qzaf.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qzd38 Qz2a17 Qz2a16 Qzd37 Qzaf.
Import Qz2a12 Qz1488 Qzd6a.
Import Qz2a24 Qz2a20 Qzd82 Qzd3a Qzce6 Qz1a0 Qz197 Qzd39.
Import Qz2a25 Qz2a23.
Import Qz150d.
Import Qz2a1b Qz2a1c Qzdf1.
Local Definition preserves_request_count {F}(s t:state 64 F) bo arr:=
forall cap,request_count_at_most s bo arr cap ->request_count_at_most t bo arr cap.




(* The three request locals preceding the deposit buffer change only locals. *)
Local Lemma through_request_decl {F}(start:state 64 F)k sh expr q bo arr pl rows n bs cell:
mapped start ->
(forall s sys,reached Qz15.entry_call start q s ->reached q s sysbody sys ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
exists t,reached q s after_deposit_loop t /\reached after_deposit_loop t sysbody sys /\
prior_withdrawal_catalog t bo arr pl rows n bs cell /\ preserves_request_count s t bo arr) ->
forall s sys,reached Qz15.entry_call start (Dec k sh expr q) s ->
reached (Dec k sh expr q) s sysbody sys ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
exists t,reached (Dec k sh expr q) s after_deposit_loop t /\reached after_deposit_loop t sysbody sys /\
prior_withdrawal_catalog t bo arr pl rows n bs cell /\ preserves_request_count s t bo arr.
Proof.
intros M Tail s sys At R Cat.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & u & Edge & Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _ (reached_child _ _ _ _ _ _ At Edge) Next
(prior_withdrawal_catalog_frame s (set_var k val s) bo arr pl rows n bs cell(path_mapped _ _ _ _ M At)eq_refl Cat))
as(t & To & Rest & Ct & Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s (set_var k val s) cap eq_refl eq_refl eq_refl eq_refl C). }
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
End Qz2a28.

Module Qz2a29.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qzd37 Qzaf.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qzd38 Qz2a17 Qz2a16 Qzd37 Qzaf.
Import Qz2a1c Qz2a1b Qz2a12 Qz1488 Qzd6a.
Import Qz2a23 Qz2a25.
Import Qz2a24 Qz2a26.
Import Qz2a27 Qz150d Qzd71 Qz14d4.

Section RequestSuffix.
Context {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs cell:word 64).
Local Definition catalog (s:state 64 F):= (prior_withdrawal_catalog s bo arr pl rows n bs cell).
Local Abbreviation counted s cap:=(request_count_at_most s bo arr cap).
Local Definition inv (s:state 64 F) cap:=forall t:state 64 F,
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
counted t cap /\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap /\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;split;[exact(counted_same bo arr s t cap W G A B Count)|].
pose proof Cat as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h & key & log & owner & tab & H & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H,H';rewrite H' in H,Alloc;injection Alloc as <-.
apply(prior_withdrawal_catalog_older s t bo arr pl rows n bs cell hp hp M H'
ltac:(unfold heap_ptr_at;now rewrite G) (conj(N.le_refl _)(proj2 Range)) A B).
- intros a _ _;now rewrite W.
- intros k _;now rewrite G.
- exact Cat.
Qed.



End RequestSuffix.

Import Qz2a28.



Import Qzd6f Qzff3.
Lemma request_payload_before_output input ctxt s0 k s sys lower bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start request_body s ->reached request_body s sysbody sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n pl+64<=w2n bo.
Proof.
intros D start At Reach Cut U P ((Bs & _ & PlEnd & _) & (idx & Journal) & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(initialized_key_before_block_output input ctxt s0 k sys lower D (reached_trans _ _ _ _ _ _ At Reach) Cut U P)
as(key & out & owner & _ & BoSys & _ & BsSys & Order).
destruct Journal as(h & buf & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers request_body=true) Reach)),Bo in BoSys.
rewrite(proj2(reached_keeps_key _ _ (proj1 Qz9fa.block_pointer_after_init) _ _ _ _ C
(eq_refl:keeps_key(strlit "bs")after_init_name request_body=true) Reach)),Bs in BsSys.
injection BoSys as <-;injection BsSys as <-;lia.
Qed.
End Qz2a29.

Module Qz2a2a.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qz171 Qz8a Qz8e7 Qz2a16.
Import Qzd6a Qz1488 Qz2a13 Qz2a18 Qz2a17.
Import Qz2a1a Qz2a1b Qz2a1c Qz150d.
Local Abbreviation catalog:=prior_withdrawal_catalog.
Lemma unchecked_return_origin {F}(s t:state 64 F) v:
mapped s ->evaluate(checked_forward,s)=(Some(panSem.Return v),t) ->
exists en fin rv,reached checked_forward s sysbody en /\
evaluate(sysbody,en)=(Some(panSem.Return rv),fin) /\state_frame en=state_frame s /\
state_frame t=state_frame fin /\clock t=clock fin.
Proof.
intros Ms Run.
change checked_forward with(DecCall(strlit "out") One (strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]after_forward:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(after_forward,?st)]=>set(cont:=st)in * end.
destruct(evaluate(after_forward,cont))as[o last]eqn:Post;injection Run as -> <-.
destruct(returning_throw_guard _ _ _ (panLang.Return(Var Local(strlit "out"))) cont last v Post)as(_ & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
exists en,z,v0;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|].
split;[exact Body|repeat split;reflexivity].
Qed.




Import Qz2a29.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
End Qz2a2a.

Module Qz2a2b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz150d Qz157a Qz1564 Qz9ab Qzd7f Qzd77 Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qza14 Qzb1 Qz1a0 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qz2a1a Qz1580 Qz157d Qz822 Qz11 Qz9d2 Qzc7 Qz1d6 Qzb.
Local Abbreviation body:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Theorem checked_fresh_catalog {F}(start s e:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->reached Qz15.entry_call start body s ->
checked_ext_entry s e ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor target,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
has_word s(strlit "target")target /\has_word e(strlit "addr")target /\
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M B U P Cut At (mid & ls & rt & Fresh & (vs & Args & Look & Tick) & ->) C CellOrder.
assert(Site:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & buf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones buf cell floor
M B Site U P Cut Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & J & Al & Low & High & Group & Active).
assert(Cm:code mid=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Fresh)(path_code _ _ (proj1 M) _ _ At))).
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[arg|]eqn:A in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cm,Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as Local Rt;subst.
apply andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one arg (eq_sym Value))as[target ->].
exists tx,log,buf,directory,floor,target;split;[exact J|split;[exact Buf|split;[exact(proj1 Bound)|split;[exact Low|split;[exact Al|split;[exact High|]]]]]].
split;[unfold has_word;rewrite(discard_call_locals _ _ _ _ Fresh)in A;exact A|split;[reflexivity|]].
lazymatch goal with |- active_block_transaction_tables ?e _ _ _ _ _ _ _ _ _ /\ _ => exact(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid e eq_refl (conj Group Active)) end.
Qed.
End Qz2a2b.

Module Qz2a2c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz459 Qze Qz1d0 Qz1dd Qzd Qzf Qz1e3 Qz5d2 Qz5d1 Qz5d3 Qz248 Qz15 Qz45f Qz1e Qz1e2 Qz822 Qza0 Qz2c4 Qz20e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz9d4 Qz9d2 Qz9d3 Qz1123 Qz9af Qz9f7 Qz45e Qz9f8 Qz257 ProtectedGlobal Qz9d5 Qzb10 Qz9d1 Qzb Qzb11.
Local Abbreviation sys:=(function_body guestFn_process_checked_system_transaction).
Local Theorem checked_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start sys s ->
exists u v ret last,reached Qz15.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & _).
assert(Mark:system_body_marker sys=true)by reflexivity.
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine (eq_refl:system_body_marker sys=true) More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz15.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal (@globals 64 F) Frame)|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]].
Qed.

Theorem checked_target_scratch {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached Qz15.entry_call start sys s ->
has_word s(strlit "target")ptr ->w2n sponge_frontier<=w2n ptr.
Proof.
intros M Base Root Ptr.
destruct(incoming_target_binding true start s ptr (proj1 M) Root Ptr)as(site & caller & scope & key & rest & Visit0 & Here & Good & Arg & G).
destruct scope;[discriminate Good|];pose proof(permitted_system_global true key Good)as Member.
assert(Target:FLOOKUP(globals s)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct(checked_after_fork start s (proj1 M) Root)as(u & v & ret & last & At & Run & Gl & From & Code).
destruct(returned_fork_target_order start u v key ret Member M Base At Run)as(p & nib & K & _ & _ & _ & Sp).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check;
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code ((proj1(forallb_forall _ _))Keys key Member) From)),Gl,K in Target.
injection Target as <-;exact Sp.
Qed.
End Qz2a2c.

Module Qz2a2d.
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
Import Qz2a2b Qz2a1a Qz2a2c Qzd2f Qz30c Qzd71 Qzd04 Qzd02.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Theorem checked_ext_active input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out checked s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
checked_ext_entry s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor target,system_builder_geometry s bs tx arr buf floor /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
has_word s(strlit "target")target /\has_word e(strlit "addr")target /\
w2n sponge_frontier<=w2n target /\w2n target+24<=w2n bs /\
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor /\
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start Out Site U P Direct Visit Run Cut C Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(evaluate_clock _ _ _ _ Run)as Ct;pose proof(path_clock_bound _ _ _ _ Visit)as Ce.
destruct(checked_fresh_catalog start s e lower bo arr pl rows n bs cell M B U P ltac:(lia) Root Direct C Cell)
as(tx & log & buf & dir & floor & target & J & Buf & Floor & Arr & Al & High & Target & Addr & Gr & Cat).
pose proof(checked_target_scratch start s target M B Root Target)as Sp.
destruct(checked_target_before_block input ctxt s0 k s target D Root Target)as(hdr & Name & Near).
pose proof(proj1(proj1 C))as Bs;rewrite Bs in Name;injection Name as <-.
destruct(output_storage_key_binding input ctxt s0 k out checked s D Out Site)as(owner & Global & Sk).
rewrite Bs in Global;injection Global as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out checked s _ _ D Out Site Bs Sk)as KeyLow.
pose proof C as(_ & _ & _ & h & d & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEnd & _).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(output_active_catalog_ext_code bs pl rows n bo arr tx log buf cell dir floor Cell High KeyEnd ltac:(lia)
input ctxt s0 k out e t target lower rv D Out (reached_trans _ _ _ _ _ _ Site Visit) (conj Gr Cat)
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P Run Cut)as(Gt & Catt).
exists tx,log,buf,dir,floor,target;split;[constructor;try assumption;unfold storage_key_order;lia|].
exact(conj J(conj Target(conj Addr(conj Sp(conj Near(conj Gr(conj Cat(conj Gt Catt)))))))).
Qed.
End Qz2a2d.

Module Qz2a2e.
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

Import Qz15ab Qz15af Qz15b0 Qz15b3 Qzd71 Qzd5b Qzd78 Qz819 Qzd79 Qza01 Qz84f Qz1a0 Qz96 Qzcf0 Qzd2e Qzd22 Qz9f8.
Import Qz30c.
Import Qzd2f Qz257 ProtectedGlobal Qz9d4 Qz9f7 Qz342 Qz9b0 Qzeba Qz8a5 Qz8a6 Qzaff Qz9af.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Lemma checked_startup_nibble input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start checked s ->reached checked s p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe (eq_refl:before_cut tail_marker system_body_marker safe_before_init checked=false) Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
Theorem checked_ext_keeps_catalog_cells input ctxt s0 k out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n sponge_frontier<=w2n pl ->
(forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->
reached Qz15.entry_call start output_init out ->reached output_init out checked sys ->
reached checked sys ext_body en ->has_word sys(strlit "target")target ->has_word en(strlit "addr")target ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,system_early_catalog_cells pl bo a ->memory last a=memory en a.
Proof.
intros D start Sponge NibOrder Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out checked sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out checked sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(early_system_cells_outside_scratch pl bs (block_key_address bs) bo PlEnd ltac:(lia) ltac:(lia) ltac:(lia) a Field)as(Above & Apart).
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf) tx a ltac:(lia) ltac:(lia) Field)as(base & len & R & W).
refine(proj2(output_active_catalog_ext_code_regions bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv (fun st=>memory st a=memory en a) D Out Ext (conj Tables Cat)
Floor ltac:(lia) Low Near Addr U P (fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen) eq_refl _ Run Cut)).
intros v z ret AtV (Group & _) TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len (or_introl R))as(_ & _ & Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
destruct(Qzd2f.checked_nibble_order input ctxt s0 k sys _ v D Root AtW)
as(nibOwner & nib & Owner & Nib & NibBs).
pose proof(checked_startup_nibble input ctxt s0 k sys _ v D Root AtW)as Eq;rewrite Nib in Eq.
pose proof(NibOrder nib (eq_sym Eq))as NibLow.
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold contained_word in W;lia).
refine(eq_trans _ Seen).
apply(witness_word_kept v z a ret (path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia) ltac:(lia) U P Witness TimeZ).
Qed.
End Qz2a2e.

Module Qz2a2f.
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

Import Qz150d Qz2a1a Qz14bb Qz9ab.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Definition checked_ext_names:=Eval vm_compute in call_closure 5000 [] [strlit "ext_code_of"].
Definition checked_ext_callee f:=existsb(fun k=>bool_decide(k=f))checked_ext_names.
Example checked_ext_globals_ok:
forallb(fun k=>forallb(Qz257.entry_ok k checked_ext_callee)(functions guestAst) &&
keeps_key k checked_ext_callee ext)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Theorem checked_ext_globals {F}(s e t:state 64 F)rv:
mapped s ->checked_ext_entry s e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->
forall k,List.In k decoder_catalog_globals ->
FLOOKUP(globals e)k=FLOOKUP(globals s)k /\ FLOOKUP(globals t)k=FLOOKUP(globals e)k.
Proof.
intros M (mid & ls & rt & Fresh & Ent & ->) Run k In.
pose proof checked_fresh_catalog_globals as Fr;pose proof checked_ext_globals_ok as Ex.
rewrite List.forallb_forall in Fr,Ex;specialize(Fr k In);specialize(Ex k In).
apply Bool.andb_true_iff in Fr as(Fc & Fk);apply Bool.andb_true_iff in Ex as(Ec & Ek).
split;[exact(run_keeps_key _ _ Fc (_,s)(proj1 M)Fk _ _ Fresh)|].
exact(run_keeps_key _ _ Ec (ext,set_locals ls(dec_clock mid))
(proj1(mapped_preserved _ _ _ _ Fresh M))Ek _ _ Run).
Qed.
End Qz2a2f.

Module Qz2a30.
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
Import Qz2a2b Qz2a1a Qz2a2c Qzd2f Qz30c Qzd71 Qzd04 Qzd02.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Import Qz2a2d Qz2a2e Qz2a2f Qz18d0 Qz13fa Qz15af Qzd39 Qz8a6 Qz9f8 Qzc4 Qz12c Qz96.
Theorem checked_ext_return input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out checked s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->
(forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->
w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->checked_ext_entry s e ->reached checked s ext e ->
evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->
prior_withdrawal_catalog e bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros D start Out Site U P Sponge Order Cell C Direct Visit Run Cut Before.
destruct(checked_ext_active input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell D Out Site U P Direct Visit Run Cut C Cell)
as(tx & log & buf & dir & floor & target & Geo & Log & Arg & Addr & Sp & Near & Gr & Cat & Gt & Catt).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
pose proof(checked_ext_globals s e t rv Ms Direct Run)as Keys.
destruct Geo as[Buf KeyOrder KeyEnd Arr Al High Floor].
assert(EGeo:system_builder_geometry e bs tx arr buf floor).
{ constructor;try assumption;unfold builder_key;rewrite(proj1(Keys (strlit "bal_key_buf") ltac:(unfold decoder_catalog_globals;cbn[List.In];tauto)));exact Buf. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj1(Keys (strlit "journal") ltac:(unfold decoder_catalog_globals;cbn[List.In];tauto)));exact Log. }
pose proof(proj1(proj1 Before))as Bs.
destruct(output_storage_key_binding input ctxt s0 k out ext e D Out (reached_trans _ _ _ _ _ _ Site Visit))as(owner & Be & Sk).
rewrite Bs in Be;injection Be as <-.
assert(Covers:forall a,system_early_catalog_cells pl bo a ->memory t a=memory e a).
{ unfold storage_key_order in KeyOrder.
assert(Low:sourceBase<=w2n target)by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
exact(checked_ext_keeps_catalog_cells input ctxt s0 k out s e t lower bs pl rows n bo arr tx log buf cell dir floor target rv D
Sponge Order Out Site Visit Arg Addr C Gr Cat Cell High ltac:(lia) ltac:(lia) Low ltac:(lia) U P Run Cut). }
destruct Before as(Payload & (idx & Journal) & _).
pose proof Journal as(h & key & j & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & Old & _).
pose proof Gt as(hp & os & fs & Hp & _ & Limit & BsEnd & TxEnd & Bst & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
apply(system_catalog_after_return e t bs pl rows n bo arr tx log buf cell dir floor idx idx EGeo Journal Sk Bs Je);
try assumption.
- intros key0 In;exact(proj2(Keys key0 ltac:(unfold decoder_catalog_globals;cbn[List.In]in *;tauto))).
- destruct Old as(Bo & Bound & _ & Fields).
split;[rewrite(proj2(Keys (strlit "bo") ltac:(unfold decoder_catalog_globals;cbn[List.In];tauto)));exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact Hp|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & Mem & W).
split;[exact Fit|split;[now rewrite Dom|]].
unfold gas_cell;rewrite Covers;[exact W|unfold system_early_catalog_cells;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto].
- destruct Payload as(_ & Low & End & Rows & Size & Values & Count);split;[exact Bst|].
repeat split;try assumption;unfold gas_cell;rewrite Covers by(unfold system_early_catalog_cells;cbn[List.In];tauto);assumption.
Qed.
End Qz2a30.

Module Qz2a31.
Import alist.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qz9ab Qz30c Qz7ca Qza14.
Import Qzd18 Qz9d2 Qzd34 Qzd35.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qz171 Qz8a Qz8e7 Qz2a16.
Import Qzd6a Qz1488 Qz2a13 Qz2a18 Qz2a17.
Import Qz2a1a Qz2a1b Qz2a1c Qz150d.
Local Abbreviation catalog:=prior_withdrawal_catalog.

Import Qz2a2a Qz2115 Qz2a30 Qz45e Qz8a6 Qz9f8 Qz12c Qzd71.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Lemma catalog_count_at_word {F}(s:state 64 F)bo arr pl rows n bs cell idx:
catalog s bo arr pl rows n bs cell ->gas_cell s bo 64=panSem.Word idx ->
request_count_at_most s bo arr (w2n idx).
Proof.
intros(_ & (j & J) & _) Word.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j (or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Word in W;injection W as <-;exists idx;split;[lia|exact(journal_output_forget _ _ _ _ J)].
Qed.
End Qz2a31.

Module Qz2a32.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1578 Qzd80 Qzd7f Qzd77 Qzd8c Qzd7d Qzecc Qz1567 Qzcfb Qzcf9 Qzcf0 Qz2c4 Qz206 Qzb Qz200 Qz7b0 Qz34c Qzda3 Qz2c1 Qza0 Qza14 Qz7ca Qz26 Qz2ef Qz1e3 Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz150d Qz10d5 Qz29f6 Qz45f Qz2be.
Import finite_map.
Import Qz15a3 Qz18d0 Qz18d1 Qzd39 Qzd37 Qz7b1 Qz7af Qz822 Qzc7 Qz15af Qz11.
Import Qz29fb Qz348 Qz15a5.
Import Qz2a03 Qz15ce Qzf20 Qz1568 Qz2115.
Import Qz156a Qz15cf.
Import Qzd9f Qz3ba Qz1564 Qz1578 Qz12c Qzdde Qz2a04.

Import Qz270b Qz2a15.

(* The incorporation catalog writer, also keeping the cells K. *)






(* Any body-local incorporation is the pre-merge one, so the strengthened catalog keeps its cells. *)



Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import panLang.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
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
Import Qzd72 Qza0.
Import Qza01.
Import Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.

Import Qzd78 Qzd73 Qzd71 Qzc44 Qzd81 Qzc45 Qz9e1 Qz849 Qzd77 Qzcf9 Qzcfb Qzcfa Qz87a Qz87e Qz7ca Qze5e Qzf12 Qz819 Qza0c Qz3c6.
Import alignment.
Import Qzd7e Qzd76.


Import Qzcf8.


Import Qz350.
Import Qz9f1 Qz7b0 Qz7af Qz250 Qz348.
Import Qz1008.
Import Qz2a09 Qze7d Qze80 Qz2222.
Import Qza01.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qz7d2.
Import Qzd10.
Import Qz9cd Qz818 Qz81b.
Import Qzf12 Qzd8d Qz989 Qz9a9.
Import Qz2a0b Qzdff Qz81e.
Import Qz17ea Qzd7d Qzd80.
Import Qz9d2 Qz2a13 Qzd6a Qz2a10 Qzd81 Qza0f.
Import Qzd6f Qzd04.
Import Qz2a0a Qzafd.
Import Qz2a0c.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2a0d Qz1e33.

Import extra.
Import asm.
Import Qzf Qzd Qz1d0 Qz1e Qz15 Qz2ef Qz1db Qz4b6 Qzc94 Qz10f8 Qz209 Qz208 Qz351 Qz1d1 Qza1 Qz50a Qza2.
Import Qz19bd Qz114a Qzcf9 Qzcf0 Qz19be Qz19ba Qz1865 Qz1866 Qz1755 Qzd35 Qzd83 Qzd14 Qz9ab Qz1753 Qz150d Qz17f9 Qz2227 Qz30c Qz7ca Qz24e Qz1e3 Qz1dd Qz1a0 Qz2c1 Qz822 Qzc7.
Import Qz1e2 Qz12c Qz1757 Qzd6a Qz17fa Qz9c9 Qza0 Qza14 Qz3c4.
Import Qz2a31 Qz2a1b.
Import SourceSemantics Parameters.
Import Qz157b Qz819 Qz1dd.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qza01 Qzc44 Qz1db Qz15ac.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz114a Qz9c9 Qz24e Qz822 Qza16.
Import Qz19bf Qze0d Qz45f Qz26.
Import Qz19c0 Qz1839 Qz19bb Qza12 Qza0c Qz81e.
Import Qz1513 Qz7b0 Qz7b1.
Import Qz7f8 Qza1 Qza2 Qz19c4 Qz7f7 Qz7b2.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import Qz19c5 Qz19ba.
(* The process_message half of a tail callback, and the body-local callbacks. *)
(* Retain the actual unchecked system caller, including the clock
   cutoff on the returning process_message body. *)
Definition pm_callbacks(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=
forall en u v,reached (function_body guestFn_process_unchecked_system_transaction) sys Qz2c4.process_body en ->
evaluate(Qz2c4.process_body,en)=(Some(panSem.Return v),u) ->lower<=clock u ->memory u a=memory en a.
Definition ext_tail_callbacks_local(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=
forall w,reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w ->
(forall en z out,state_frame en=state_frame w ->reached(function_body guestFn_process_unchecked_system_transaction)sys message_wrapper en ->reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\
(forall en z out,state_frame en=state_frame w ->forall u v,reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a).

Import panLang.
Local Lemma pm_lookup_actual:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(Qz2c4.process_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma local_callbacks_of(start sys:state 64 HostMemory.HostMemory)lower(a:word 64):
code sys=guest_table ->pm_callbacks start sys lower a ->
(forall u v,reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark u ->evaluate(system_incorporate_call,u)=(None,v) ->memory v a=memory u a) ->
ext_tail_callbacks_local start sys lower a.
Proof.
intros C Pm Keep w W;split.
{ intros en z out Same Actual Visit Call Cut req Lo Hi p st args pc ls sh v u Path Here Enter Eval.
pose proof(top_reached_reached Path)as Reach.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Reach Step)as Child.
pose proof(reached_return_time _ _ _ _ Child)as T;rewrite Call,Eval in T;cbn[snd]in T.
destruct Enter as(vs & Args & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Actual Reach))
pm_lookup_actual Lookup)as ->.
exact(Pm _ u v (reached_trans _ _ _ _ _ _ Actual Child) Eval ltac:(lia)). }
intros en z out Same u v Visit Call Here Mem G Cl Out req Lo Hi Inc0 Cut;exact(Keep u v Here Inc0).
Qed.
End Qz2a32.

Module Qz2a33.
Import Qz30c Qz2ef Qz2208 Qz222d Qz150d.
Import Qz26 Qz45f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd7d Qzd77 Qz7ca Qz2be Qz34c Qz2c4 Qzb Qz1e3 Qza0 Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


(* Pair (account + storage index) version of ReturningSystemCatalogDriver. *)

(* Re-exports the transaction-record keep of the Publish step. *)
Import Qz2c4.
Import Qz1957.
Import Qzcf0.
(* Extract the pre-start journal seed from the prepared path and carry it
   through the actual frame_start.  Keep the resulting obligations local
   to the one run_frames invocation chosen by this beacon. *)
Import Qz2703 Qz2705 Qz2a32 Qz15a4 Qz1159 Qz2659.
Theorem system_pm_frame input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail actual ->has_word actual(strlit "msg")message ->
evaluate(process_child_tail,actual)=(Some(panSem.Return(ValWord frame)),final) ->
forall a,w2n a+8<=w2n message ->memory final a=memory actual a ->pm_callbacks start sys lower a.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(returning_system_catalog_at_reserved_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_tx_rollback input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns address
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(Cs:code sys=guest_table)by exact(path_code _ _ (proj1 Mo) _ _ Site).
assert(actual=after)by(eapply unique_system_preparation;[exact Cs|eapply reached_trans;[exact Here|apply child_tail_preparation_site]|exact(reached_trans _ _ _ _ _ _ Body(reached_trans _ _ _ _ _ _ TailAt(child_tail_preparation_site after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _ <-.
unfold has_word in Message,Msg;rewrite Msg in Message;injection Message as <-.
intros a Low Keep en z v Entry Eval Clock.
assert(en=process)by exact(system_process_unique sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _ <-.
change(memory(state_frame mid)a=memory process a);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg a Low)).
Qed.

Lemma beacon_env_room input ctxt s0 k b lower bo arr pl rows n bs cell be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
destruct(block_entry_word start b lower M (declaration_base _ _ _ D) U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env & hpE & Be & Hp & Room & _).
rewrite BeB,Be in Name;injection Name as <-.
destruct(Entry _ hpE Hp Room)as(_ & BoB).
destruct Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _).
rewrite BoB in N;injection N as <-;exact Room.
Qed.
End Qz2a33.

Module Qz2a34.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qz9b Qz145a Qz166b Qz819 Qz848 Qza0 Qz13fc Qzd81 Qz1a0 Qzf0f Qzd8d Qzc45 Qz89e Qz84d Qza12 Qz12c Qz1bd Qz1457 Qzdff Qz1a43 Qz769 Qz1a57 Qz1a40 Qz1a4b Qz1a44 Qz1a39 Qz1ef8 Qz96 Qzd7b.

(* The cells an account-scan call keeps for S1-S3: the block record (with its bs+72 slot), the
   transaction record, and every row other than the account index at bs+72 and the code table at tx+40. *)
Definition scan_kept {F}(u:state 64 F)(bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:=
(b=bs /\len=80) \/(b=tx /\len=72) \/
exists r,List.In r rows /\table_address r<>load_table(memory u)bs 72 /\table_address r<>load_table(memory u)tx 40 /\instance_segments r b len.

Lemma forall2_in_right {A B}(R:A->B->Prop)xs ys y:List.Forall2 R xs ys ->List.In y ys ->exists x,List.In x xs /\R x y.
Proof. intros H;induction H as[|x y0 xs ys Rxy _ IH];[intros []|intros [<-|I];[exists x;split;[now left|exact Rxy]|destruct(IH I)as(x' & I' & R');exists x';split;[now right|exact R']]]. Qed.

Lemma kept_gas_cell {F}(u v:state 64 F)(K:word 64->N->Prop)base len off:
owns_kept K u v ->K base len ->off+8<=len ->w2n base+len<dimword 64 ->gas_cell v base off=gas_cell u base off.
Proof. intros Keep Kb O Fit;unfold gas_cell;apply(Keep base len _ Kb);unfold contained_word;rewrite frame_slot_offset by lia;lia. Qed.

Lemma word_value_eq(a b:word 64):panSem.Word a=panSem.Word b ->a=b.
Proof. intros E;now injection E. Qed.

(* S1-S3 across one account-scan call: the index is unchanged (storage_index_origin), the kept rows are
   the same instances, the bs+72 row is covered by scan_index_separation (it is fresh-ready) and the
   tx+40 row sits at or above buf, past the index span. *)
Theorem storage_index_protected_scan_step {F}(u v:state 64 F)bs tx buf arr dir hu os fs:
memaddrs v=memaddrs u ->be v=be u ->heap_ptr_at u hu ->
List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])os ->List.Forall2(represents_block_row u tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready u hu r) ->
w2n bs+80<w2n tx ->w2n tx+72<w2n hu ->
(forall h,heap_ptr_at v h ->w2n hu<=w2n h) ->
owns_kept(scan_kept u bs tx(os++fs))u v ->storage_index_origin u v ->
named_storage_index_span v dir buf ->w2n buf<=w2n(load_table(memory v)tx 40) ->
(forall h r,heap_ptr_at v h ->reusable_instance_ready v h r ->table_address r=load_table(memory v)bs 72 ->instance_ready v h r) ->
scan_index_separation v bs ->
storage_index_protected u bs tx buf arr ->storage_index_protected v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0 & H0 & G0 & I0).
assert(h0=hu)by(unfold heap_ptr_at in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1 & S2 & S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:load_table(memory v)bs 72=load_table(memory u)bs 72).
{ change(theWord(gas_cell v bs 72)=theWord(gas_cell u bs 72));f_equal;apply(kept_gas_cell u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:load_table(memory v)tx 40=load_table(memory u)tx 40).
{ change(theWord(gas_cell v tx 40)=theWord(gas_cell u tx 40));f_equal;apply(kept_gas_cell u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
(* a kept row of u is a ready instance at v *)
assert(KeptReady:forall r,List.In r(os++fs) ->table_address r<>load_table(memory u)bs 72 ->table_address r<>load_table(memory u)tx 40 ->reusable_instance_ready v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
(* the row at v for a spec is the u row for that spec, unless it sits at one of the two changed slots *)
assert(Same:forall base specs rows p spec len,(base=bs /\len=80 \/base=tx /\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->
List.Forall2(represents_block_row u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->
List.In spec specs ->represents_block_row v base spec p ->reusable_instance_ready v hv p ->
table_address p<>load_table(memory v)bs 72 ->table_address p<>load_table(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(row_binding_member u base specs rows spec Rows Ins)as(pre & r & post & Eq & Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_ & Gp) & _);destruct Rr as((_ & Gr) & _).
assert(Cell:gas_cell v base(record_offset spec)=gas_cell u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)];
[apply(kept_gas_cell u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(kept_gas_cell u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply word_value_eq in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(reusable_address_unique v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p & In & PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(table_address p=load_table(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(table_address p=load_table(memory v)tx 40))as[E40|N40].
{ pose proof(reusable_segment_above_address v hv p b len Rp PS)as Above.
pose proof(proj2(Span hv ix Hv G' I' c k Sg))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(forall2_in_right _ _ _ _ B' In)as(spec & Is & Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))block_offsets Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(forall2_in_right _ _ _ _ T' In)as(spec & Is & Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))tx_offsets Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.
End Qz2a34.

Module Qz2a35.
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
Import Qz1a40.
Import Qz1a4b.
Import Qz1a39.
Import Qz18cb.
Import Qz7ca.
Import Qz45e.
Import Qz9f8.
Import Qz13fa.
Import Qz1a15.
Import Qz1580.
Import Qz26.
Import Qza01.
Import Qz2be.
Import Qzd7d.
Import Qz166b.
Import Qz769.
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qza0c Qz1a3e Qz1a3c.
Import Qz1a68.
Import Qz2a34 Qz1a57 Qz1a4e Qzdff Qz2669 Qz1723 Qz19f Qz268d.

Definition block_outer_empty {F}(s:state 64 F)bs:=
forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw.

Lemma block_empty_frame {F}(u v:state 64 F)bs:
state_frame v=state_frame u ->block_outer_empty u bs ->block_outer_empty v bs.
Proof. intros E Em;change(block_outer_empty(state_frame v)bs);now rewrite E. Qed.

Lemma block_empty_keep {F}(s t:state 64 F)bs (K:word 64->N->Prop) len os hp:
List.Forall2(represents_block_row s bs)block_rows os ->
(forall r,List.In r os ->reusable_instance_ready s hp r) ->
w2n bs+len<dimword 64 ->40<=len ->K bs len ->
(forall q,List.In q os ->table_bytes q=20 ->gas_cell s bs 32=Word(table_address q) ->K(table_address q)88) ->
owns_kept K s t ->block_outer_empty s bs ->block_outer_empty t bs.
Proof.
intros Bl Rd Fit Low Region Header Keep Empty bw Slot.
rewrite(kept_gas_cell s t K bs len 32 Keep Region Low Fit)in Slot.
destruct(row_binding_member s bs _ os (Build_record_table 32 20 24 32) Bl ltac:(cbn;tauto))
as(xs & q & ys & Eq & (_ & Stamp) & Width & _).
assert(Q:List.In q os)by(rewrite Eq;apply List.in_elt).
change(gas_cell s bs 32=Word(table_address q))in Stamp.
rewrite Stamp in Slot;injection Slot as <-.
pose proof(ready_segments_below s hp q (table_address q)88(Rd q Q)(or_introl(conj eq_refl eq_refl)))as Bound;pose proof(w2n_lt hp)as HpLim.
pose proof(Header q Q Width Stamp)as H.
unfold root_known_empty,gas_cell.
apply eq_trans with(memory s(table_address q+n2w 56)%w);[|exact(Empty _ Stamp)].
apply(Keep _ _ _ H);unfold contained_word;rewrite frame_slot_offset;lia.
Qed.

Lemma scan_block_empty {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
List.NoDup(map table_address((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->owns_kept(scan_kept s bs tx(os++fs))s t ->
block_outer_empty s bs ->block_outer_empty t bs.
Proof.
intros Bl Tl Rd ND Fit Keep.
destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix & tail & B & T & ->).
inversion T as[|spec mark sl ol Bound Nil];subst;inversion Nil;subst.
assert(Incl:forall q,List.In q prefix ->List.In q((prefix++[mark])++fs)).
{ intros q I;apply in_or_app;left;apply in_or_app;now left. }
refine(block_empty_keep s t bs _ 80 prefix hp B (fun q I=>Rd q(Incl q I)) Fit ltac:(lia)
(or_introl(conj eq_refl eq_refl)) _ Keep).
intros q I W Stamp;right;right;exists q;split;[exact(Incl q I)|split;[|split]].
- destruct Bound as((_ & M) & _);change(gas_cell s bs 72=Word(table_address mark))in M.
change(table_address q<>theWord(gas_cell s bs 72));rewrite M.
rewrite <-!List.app_assoc in ND;apply(distinct_parts prefix _ q mark ND I);now left.
- destruct(row_binding_member s tx _ fs (Build_record_table 40 52 56 8) Tl ltac:(cbn;tauto))
as(us & codeRow & vs & C & (_ & Code) & Size & _).
change(gas_cell s tx 40=Word(table_address codeRow))in Code.
change(table_address q<>theWord(gas_cell s tx 40));rewrite Code;intro E.
assert(J:List.In codeRow((prefix++[mark])++fs))by(apply in_or_app;right;rewrite C;apply List.in_elt).
pose proof(reusable_address_unique s hp hp q codeRow(Rd q(Incl q I))(Rd codeRow J) E)as Same.
change(table_bytes codeRow=52)in Size;congruence.
- left;split;reflexivity.
Qed.
End Qz2a35.

Module Qz2a36.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9ca Qzc44 Qz84d Qz848 Qz19bc Qz2a35 Qz19f Qz19c5 Qz12c Qza01.
Open Scope N_scope.

(* Only the block outer handle and its root need to be framed. The block
   read tables in the same allocation band can change during execution. *)
Definition outer_seed {F}(s:state 64 F)bs tab:=
gas_cell s bs 32=Word tab /\root_known_empty s tab /\
w2n bs+80<=w2n tab /\w2n tab+88<=w2n(block_key_address bs).

Theorem initial_outer_seed {F}(s:state 64 F)bs arr:
sourceBase<=w2n bs ->initial_block_tables s bs ->
rows_at_base s bs arr /\exists tab,outer_seed s bs tab.
Proof.
intros Low Init;split.
- exact(initial_block_receipt_rows s bs (block_key_address bs) arr Low Init (N.le_refl _)).
- destruct Init as(L & _ & Rows).
destruct(ordered_row_member s bs _ _ (List.app block_rows (cons account_index_table nil)) (Build_record_table 32 20 24 32)
ltac:(right;right;right;left;reflexivity) Rows)
as(tab & stop & A & ((_ & Slot) & Size & (ks & ns & os & half & _ & _ & Empty & _)) & B).
exists tab;split;[exact Slot|split;[exact Empty|lia]].
Qed.

Lemma outer_seed_keep {F}(s t:state 64 F)bs tab:
outer_seed s bs tab ->gas_cell t bs 32=gas_cell s bs 32 ->
gas_cell t tab 56=gas_cell s tab 56 ->block_outer_empty t bs.
Proof.
intros(Slot & Empty & _) H R bw W;rewrite H,Slot in W;injection W as <-.
unfold root_known_empty;rewrite R;exact Empty.
Qed.
End Qz2a36.

Module Qz2a37.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1db.
Import Qz1e.
Import Qzf Qzd Qz1d0 Qz1dd Qz342 Qz17ec Qz30c Qzcf9 Qzcf0 Qzcfb Qz1f70.
Open Scope N_scope.

(* A size fingerprint: node count and call count. *)
Fixpoint pcalls(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>pcalls a+pcalls b
|Dec _ _ _ a|While _ a=>pcalls a
|DecCall _ _ _ _ a=>S(pcalls a)
|Call _ _ _=>1
|_=>0 end.
Fixpoint passigns(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>passigns a+passigns b
|Dec _ _ _ a|While _ a|DecCall _ _ _ _ a=>passigns a
|Assign _ _ _=>1
|_=>0 end.
Definition fp(p:prog 64):nat*nat*nat:=(psize p,pcalls p,passigns p).
Definition fp_eqb(x y:nat*nat*nat):bool:=Nat.eqb(fst(fst x))(fst(fst y)) &&Nat.eqb(snd(fst x))(snd(fst y)) &&Nat.eqb(snd x)(snd y).
Lemma fp_eqb_refl x:fp_eqb x x=true.
Proof. unfold fp_eqb;now rewrite !Nat.eqb_refl. Qed.
(* A program having a non-entry child with a given fingerprint. *)
Definition child_of_size(n:nat*nat*nat)(p:prog 64):bool:=match p with
|Dec _ _ _ a=>fp_eqb(fp a)n
|Seq a b|If _ a b=>fp_eqb(fp a)n ||fp_eqb(fp b)n
|While _ a=>fp_eqb(fp a)n ||fp_eqb(fp p)n
|DecCall _ _ _ _ q=>fp_eqb(fp q)n
|Call(Some(_,Some(_,(_,h))))_ _=>fp_eqb(fp h)n
|_=>false end.

(* Reaching a program of size n that is never a non-entry child goes through a call entry: the clock
   strictly drops. *)
Lemma entry_reach_strict {F}(n:nat*nat*nat)root(t en:state 64 F)q:
fp root<>n ->guest_sites(child_of_size n)root=[] ->code t=guest_table ->
reached root t q en ->fp q=n ->clock en<clock t.
Proof.
intros Root Sites C R Q;inversion R as[E1 E2|p u q' x Rp Step E1 E2];subst;[congruence|].
assert(NoChild:child_of_size(fp q)p=false).
{ destruct(child_of_size(fp q)p)eqn:B;[|reflexivity].
pose proof(reached_selected(child_of_size(fp q))_ _ _ _ C Rp B)as In;rewrite Sites in In;contradiction. }
pose proof(path_clock_bound _ _ _ _ Rp)as Pu.
clear - Step NoChild Pu.
destruct Step;cbn[child_of_size]in NoChild;
try match type of NoChild with context[if ?c then _ else _]=>destruct c end;
try (rewrite fp_eqb_refl in NoChild;rewrite ?Bool.orb_true_r in NoChild;discriminate NoChild);
match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & _ & NZ) end;cbn;lia.
Qed.

Example beacon_tail_entry_check:
fp after_beacon<>fp(function_body guestFn_process_unchecked_system_transaction) /\
guest_sites(child_of_size(fp(function_body guestFn_process_unchecked_system_transaction)))after_beacon=[].
Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.

(* A canonical beacon callee entry is never reached again after a beacon body run returns. *)
Theorem canonical_not_after {F}(b f en:state 64 F):
mapped b ->system_call_entry beacon_args b en ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)f ->
after_system_return beacon_args b after_beacon f en ->False.
Proof.
intros M C R(rv & mid & t & Ev & _ & Cl & Rt & Rs).
assert(Cen:clock en=clock b-1)by(destruct C as(vs & body & ls & rt & _ & _ & ->);reflexivity).
destruct beacon_call_shape as(S & A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")beacon_args)after_beacon)b(function_body guestFn_process_unchecked_system_transaction)f)by(rewrite <-A,<-S;exact R).
destruct(direct_system_entry_canon beacon_args after_beacon b f M R')as(e0 & _ & _ & C0 & W0).
assert(Ce0:clock e0=clock b-1)by(destruct C0 as(vs & body & ls & rt & _ & _ & ->);reflexivity).
assert(Fb:clock f<=clock b-1).
{ destruct W0 as[<-|(rv' & mid' & t' & Ev' & _ & Cl' & _ & Rs')];[lia|].
pose proof(path_clock_bound _ _ _ _ Rs');pose proof(evaluate_clock _ _ _ _ Ev');lia. }
pose proof(evaluate_clock _ _ _ _ Ev).
assert(Ct:code t=guest_table).
{ rewrite(reached_code _ _ _ _ Rt);exact(proj1 M). }
destruct beacon_tail_entry_check as(Ne & Sites).
pose proof(entry_reach_strict _ after_beacon t en _ Ne Sites Ct Rs eq_refl);lia.
Qed.
End Qz2a37.

Module Qz2a38.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz150d Qz15 Qzcf9 Qzcf0 Qz1e Qz26 Qz1d0 Qzf Qzd Qz2ef Qza0 Qzb Qz7ca Qz45e Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1957.
Import Qz26dd Qz114a Qz1f70 Qz2a37.
(* The certificate uses the workspace cell. The callee's target need not
   be that cell. Identify the two catalogs by the actual beacon bindings. *)
Theorem beacon_caller_pair input ctxt s0 k b sys lower bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
system_call_entry beacon_args b sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\
state_frame sys=state_frame b /\prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell.
Proof.
intros D start At Pl Sys Frame Cut U P Prior Sp End.
destruct(first_beacon_catalog_pair input ctxt s0 k sys lower D Sys Cut U P)
as(b2 & first & bo2 & arr2 & pl2 & rows2 & n2 & bs2 & At2 & Body & Same & Which & J & W & Index & SIndex & Pairs &
hp & directory & parts & keybuf & SView & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
pose proof(unique_beacon_call_state start b2 b(evaluate_decls_functions _ guestAst s0 D)At2 At)as ->.
destruct Prior as(Payload & (idx & Journal) & _ & h & d & ps & rs & zs & kb & lo & _ & _ & _ & _ & _ & KeyEnd & _).
pose proof Payload as(Bs & _ & _ & _ & _ & Row & Count).
destruct W as(Pl2 & Bs2 & _ & _ & _ & _ & Row2 & Count2).
unfold has_word in Pl,Pl2;rewrite Pl in Pl2;injection Pl2 as Epl;subst pl2.
rewrite Bs in Bs2;injection Bs2 as Eb;subst bs2.
rewrite Row in Row2;injection Row2 as Er;subst rows2.
rewrite Count in Count2;injection Count2 as En;subst n2.
pose proof J as(h2 & k2 & l2 & owner2 & tab2 & _ & _ & _ & _ & _ & _ & _ & _ & (N2 & _ & _ & Fields2) & _).
pose proof Journal as(h1 & k1 & l1 & owner1 & tab1 & _ & _ & _ & _ & _ & _ & _ & _ & (N1 & _ & _ & Fields1) & _).
change(FLOOKUP(globals(state_frame first))(strlit "bo")=Some(ValWord bo2))in N2.
rewrite Same in N2;change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo2))in N2.
rewrite N1 in N2;injection N2 as Ebo;subst bo2.
destruct(Fields2 56 arr2 ltac:(now left))as(_ & _ & A2).
destruct(Fields1 56 arr ltac:(now left))as(_ & _ & A1).
change(gas_cell(state_frame first)bo 56=Word arr2)in A2;rewrite Same in A2.
change(gas_cell b bo 56=Word arr2)in A2;rewrite A1 in A2;injection A2 as Ea;subst arr2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct Which as[<-|Later];[|exfalso;exact(canonical_not_after b first sys (path_mapped _ _ _ _ M At) Frame Body Later)].
split;[exact Body|split;[exact Same|]].
split.
- change(block_payload_words(state_frame first)pl rows n bs);rewrite Same;exact Payload.
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell cell Sp End)(conj Buffer(conj KeyReg(conj SIndex(conj SView Pairs))))))).
Qed.
End Qz2a38.

Module Qz2a39.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qzcad Qz2c1 Qz1cd1 Qz1f54 Qz2e3 Qz2c0 Qz208 Qzd Qz257 Qz258 Qzb Qzc07 Qz50f Qz45f Qzce4 Qzc98 Qz45e Qz382 Qz24e Qz26 Qzcae Qzcab Qzcc0 Qz30c Qz184a Qz1843 Qz7a6 Qz11 Qz428 Qz50a Qz351 Qz509 Qz1e Qz1d5 Qz2ef Qz7ca Qz1d0 Qzd58 Qzca9 Qza1 Qz432 Qzcbf Qza2 Qzf Qz15 Qz9c9 Qzc81 Qz1e2 Qzc9b Qz1845 Qz1847 Qzce2 Qzc7 Qzcaa Qzaf Qz9b Qzd7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem world_versioned_input_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start vvh_site t ->
guest_arenas t /\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\payload_world t pl /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz45f.declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route)(proj1 M) Root)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(initialized_hash_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) At)
as(si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Ptr & Low & Cap) & Rows).
destruct(hash_payload_world input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) At)
as(ptr & val & _ & _ & Inp & _ & _ & Obj0 & World).
unfold has_word in Inp;rewrite Input in Inp;injection Inp as <-.
rewrite Obj in Obj0;injection Obj0 as <-.
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ To);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz258.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz258.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) block_hash_allocation _ _ _ (proj1 Ms) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) block_hash_allocation _ _ _ (proj1 Ms) eq_refl To));auto|].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_validation_input_spans input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->
reached Qz15.entry_call start validation_site s ->
guest_arenas s /\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\has_word s(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory s si=Word pl /\allocated_through(w2n hdr)(globals s) /\payload_world s pl /\decoded_tx_spans s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(b & V & Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(world_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) V)
as((hp & fp & sp & Ptr & Order) & si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Hp & Low & High) & World & Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) vvh_site _ _ _ (proj1 Mb) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) vvh_site _ _ _ (proj1 Mb) eq_refl To));auto|].
apply(transport_decoded_spans b s pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.


Theorem world_environment_input_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock out ->
reached Qz15.entry_call start environment_setup out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word out(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory out si=Word pl /\allocated_through(w2n hdr)(globals out) /\payload_world out pl /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & q & t & [= <-] & Edge & _ & <-).
assert(Next:reached validation_site s environment_setup t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(world_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia) Visit)
as((hp & fp & sp & P & O) & si & pl & hdr & Block & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & World & Rows).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)as(ws & HpW & W).
pose proof(validation_input_digit_order input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
assert(Normal:evaluate(validation_call,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz15.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
pose proof(validator_division_frame start en ws M At W)as Writes.
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) validation_site _ _ _ (proj1 Ms) eq_refl Next));exact Block|].
split;[exact(validation_nibble_before_payload input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) validation_site _ _ _ (proj1 Ms) eq_refl Next));auto|].
apply(transport_decoded_spans s _ pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_execute_suffix_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start execute_suffix t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\payload_world t pl /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Site & Path).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct(world_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ At);lia) Site)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & World & Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ At);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) environment_setup _ _ _ (proj1 Ms) eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
+ split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) environment_setup _ _ _ (proj1 Ms) eq_refl At));auto|].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_block_entry_spans input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock en ->
reached Qz15.entry_call start block_body en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory en si=Word pl /\allocated_through(w2n hdr)(globals en) /\payload_world en pl /\decoded_tx_spans en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(ProofBatch0075.Qz184a.timed_execute_caller start en M Root)as(c & Call & Time & G & Mem & _ & S).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup) (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(world_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia) Z)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & World & Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
split;[unfold payload_world;rewrite G;exact World|].
apply(transport_decoded_spans c en pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qz2a39.

Module Qz2a3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz1cd1 Qz2a39 Qz1f54 Qz19a8 Qzc9a Qzcf0 Qz2c0 Qz2be Qz208 Qz12c Qz257 Qzb Qz50f Qz26 Qz30c Qz351 Qz1e Qz2ef Qz7ca Qz3b0 Qz19a7 Qz1dd Qz1d0 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Theorem output_payload_world input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->payload_world out pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(world_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _ & World & _).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
exact World.
Qed.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_payload_world input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->payload_world b pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
assert(T:lower<=clock out)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia).
assert(L:has_word out(strlit "pl")pl)by(unfold has_word in *;rewrite <-Keep;exact Pl).
destruct(output_payload_world input ctxt s0 k lower out pl D U P Visit T L)as(ws & W & End).
exists ws;rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) output_init out _ _ (proj1(path_mapped _ _ _ _ M Visit)) eq_refl (route_reaches _ _ _ _ _ Path))).
exact(conj W End).
Qed.

Lemma beacon_world_floor input ctxt s0 k b lower pl p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
reached beacon_call_site b p s ->payload_world s pl.
Proof.
intros D start U P At Cut Pl Path.
destruct(beacon_payload_world input ctxt s0 k b lower pl D U P At Cut Pl)as(ws & W & End).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ At)as C.
exists ws;rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) beacon_call_site b p s C eq_refl Path)).
exact(conj W End).
Qed.
End Qz2a3a.

Module Qz2a3b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz2260 Qz2331 Qz2275 Qz21dc Qz28de Qz233d Qz260d Qz2259 Qz2258 Qz1f5d Qz21c9 Qz225f Qzd77 Qzd Qz13eb Qz13e3 Qz45e Qz136 Qzd9f Qzfc5 Qz1c53 Qz1c4c Qzd6c Qz377 Qz483 Qz1c55 Qz487 Qzf57 Qz1d1 Qz1e Qz95b Qz986 Qze13 Qz2ef Qz7ca Qz1928 Qzf69 Qz1d0 Qza14 Qza0 Qza1 Qz279 Qz1e3 Qzf Qz15 Qza01 Qz982 Qzaf Qzb4.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_storage_exit input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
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
split;[exact(refund_storage start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c53.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(storage_layout_frame start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (One Yes)).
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
End Qz2a3b.

Module Qz2a3c.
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
Import Qzd80 Qz1cd5 Qz2594 Qz2118 Qz1f5d Qz2172 Qzd77 Qz170b Qzd6c Qz281 Qz1ce7 Qz1210 Qz150a Qzdff Qzf Qz819 Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma world_storage {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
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
End Qz2a3c.

Module Qz2a3d.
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
Import Qz20d0 Qz211f Qz1a5b Qz2902 Qz2119 Qz2a3b Qz2c4 Qzfa.
Import Qzf76 Qz23b8 Qz23b7 Qz23a7 Qz286c Qz20d2 Qz238d Qz23a3 Qz207e Qz2275 Qz2271 Qz238f Qz286d Qz261f Qz23a8 Qz23a9 Qz286e Qz244b Qz2453 Qz233d Qz234a Qz2263 Qz23b2 Qz2328 Qz286f Qz226a Qz1f5d Qz21c9 Qz25fe Qz25da Qz2870 Qz23a2 Qz23b3 Qz1f71 Qzd77 Qz12c Qzd Qz13e3 Qz45e Qz200 Qz206 Qze0d Qz36a Qzd9f Qz490 Qz26 Qz1bc3 Qzd6c Qz1ae7 Qz487 Qzf57 Qz1e Qz13b8 Qz2ef Qz1c59 Qz7ca Qzf69 Qz1d0 Qza0 Qza1 Qz279 Qz1cb4 Qz1e3 Qzf Qz15 Qza01 Qz982 Qz118b Qzaf.
Import Qz2901 Qz2a3c Qz260c Qz2616 Qz23ef Qz2260 Qz21cc Qz1cd5 Qza14 Qz9b Qz1a0.
Import alignment.
Import Parameters.
Import Qz211b Qz260a.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_storage_closed op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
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
refine(launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_storage_exit s bs pl rows n bo arr tx log buf address msg fence first lo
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
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(reduce_price s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(quiet_setup_failure s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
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
refine(world_storage start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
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
End Qz2a3d.

Module Qz2a3e.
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
Import Qz1cd5 Qz1cdf Qz23b7 Qz20d0 Qz2901 Qz1f55 Qz1f5c Qz1a5b Qz2260 Qz2902 Qz23a3 Qz2119 Qz23c2 Qz2118 Qz23c0 Qz2275 Qz2349 Qz23fd Qz29d2 Qz21dc Qz23bf Qz244d Qz2456 Qz244b Qz2631 Qz245f Qz2458 Qz245a Qz2263 Qz1f3b Qz1f5d Qz23b3 Qz1f5e Qz2172 Qzd77 Qzd Qz13e3 Qz45e Qz1a9c Qz200 Qze0d Qz36a Qzd9f Qz490 Qz1bc3 Qzd6c Qz1ae7 Qz487 Qzf57 Qz1e Qz2c4 Qzfa Qz2ef Qz7ca Qz1d0 Qza14 Qz130e Qza0 Qza1 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz982 Qzaf.
Import Qz2580 Qz21ce Qz21cc.
Import Qz2630 Qz262a.
Import Qz211b Qz260a.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_storage_closed op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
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
refine(launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(paid_storage_exit s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact E).
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(readable_sender s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(paid_accounts_only s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(reduce_paid_price s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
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
D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct(live_cache_unique pre ws item w q PreCache (proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End Qz2a3e.

Module Qz2a3f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20d0 Qz211f Qz2119 Qz1d97 Qz1a6c Qz24aa Qz244b Qz255c Qz1f5d Qzd77 Qzd Qz1622 Qz45e Qz1935 Qzda6 Qz200 Qzd9f Qzd6c Qz1ae7 Qz1e Qz2c4 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qza01 Qz1847.
Import Qz1928.
Import Qz211b Qz260a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem sload_storage_closed input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
G t /\driver_stack_placed t /\Live t /\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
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
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(Gt & StackT & RowsT & Pt & next & Ct & GapT & LocT & Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
- destruct RowsT as(prior & (rn & State) & Bound);exists prior;split;[exists rn,items;exact State|exact Bound].
- exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qz2a3f.

Module Qz2a40.
Import Qzeba.
Import Qz9f8 Qz8a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20d0 Qz2566 Qz211f Qz257a Qz2331 Qz2119 Qz1d97 Qz1a6c Qz24aa Qz244b Qz22a5 Qz1f5d Qzd77 Qzd Qz1622 Qz45e Qz1935 Qzda6 Qz200 Qz96 Qzd9f Qzd6c Qz1ae7 Qz1e Qz2c4 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qza01 Qz1847.
Import Qz1928.
Import Qz211b Qz260a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem sstore_storage_closed input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
G t /\driver_stack_placed t /\Live t /\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Target Layout.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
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
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(proj1(proj2 Target))as Marks.
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & K & Place).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct K as[K0|K0].
- destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia) Lev)
as(Gt & StackT & new & RowsT & Pt & next & Ct & GapT & LocT & Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+ destruct RowsT as(prior & (rn & State) & Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+ exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
- destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia) Lev)
as(Gt & StackT & new & RowsT & Pt & next & Ct & GapT & LocT & Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+ destruct RowsT as(prior & (rn & State) & Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+ exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qz2a40.

Module Qz2a41.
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
Import Qz1cd5 Qz20d0 Qz2580 Qz25a4 Qz211f Qz1f5c Qz1a5b Qz21cc Qz21ce Qz2119 Qz244b Qz1f5d Qzd77 Qzd Qz45e Qz200 Qzd9f Qz1bc3 Qzd6c Qz1ae7 Qz1e Qz2c4 Qz7ca Qz1d0 Qz1e3 Qzf Qz15.
Import Qz271b Qz2715.
Import Qz211b Qz260a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem destruct_storage_closed input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

refine(destruct_storage_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good _ Layout).
destruct Read as(Loc & Marks & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
exact(destruct_placed s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj (conj (proj1(proj1 X)) L)Ix))) (Loc ev E) Order Fetch Call).
Qed.
End Qz2a41.

Module Qz2a42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qz1cd0 Qz1ceb Qz219c Qz1ce9 Qz21dd Qz21df Qz1f0c Qz1f0e Qz1f0d Qz1cdf Qz22cc Qz21a1 Qz1f5c Qz2118 Qz2276 Qz249a Qz2448 Qz25f4 Qz2555 Qz2556 Qz2467 Qz249b Qz1d89 Qz2172 Qz12c Qzd Qz1cc8 Qz45e Qz1a9c Qz96 Qz26 Qz120e Qzd6c Qz11a8 Qz483 Qz1cb5 Qzf33 Qzf38 Qz1e Qz19c8 Qze13 Qz13b8 Qz11e9 Qz2ef Qz7ca Qz1d0 Qza14 Qz130e Qz1e3 Qzf Qz1d85 Qz15 Qz13fe Qz118b Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_self_placed input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz15.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
readable_key bs tx msg fence first h target ->transaction_fields_after_record h tx ->
witness_cache_after_workspaces start ws ->
let P:=fun s=>cache_placed s ws bs /\cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
preserves_regions h s bs tx msg fence first /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & _ & J0 & Ix0 & _).
refine(selfbalance_fee_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Placed & Cc & Rows & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_placed_eq x y ws bs F Placed)|].
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(regions_frame h x y _ _ _ _ _ F Rec)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx (Placed & Cc & Rows & Rec & J & Ix & a & b & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split.
{ apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & _ & Keep).
pose proof Cc as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia. }
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(regions_stack stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))))).
- intros en z v Site (mid & Fee & Eq) Key (Placed & Cc & Rows & Rec & J & Ix & a & b & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(get_account_placement input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc Placed)|].
split;[exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc)|].
split;[exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) Floor Before After target Kp Kb Key Rows)|].
destruct(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L) Floor target Kp Kb Key)as(Reg & High).
split;[exact(regions_compose h en z _ _ _ _ _ Rec Reg)|].
split;[exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get)as(I & Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
(path_mapped _ _ _ _ M Root) Fr (proj1(proj1(proj1 J0))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia) Get)
as(Iz & Linked & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ destruct(cache_slot_below_block en ws bs item (proj1 Cc) Placed)as(Bottom & Ceiling).
apply(cache_placed_slab en z ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
intros q W BoundQ.
exact(resident_getter_band input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target v
D M Sys Visit U V Bottom Ceiling (proj1 L) Work Floor Kp Kb Key Get ltac:(lia) q ltac:(lia) BoundQ). }
split;[exact(resident_getter_cache input ctxt s0 k lower sys en z ws item kb bs pl rows n bo arr tx log builder msg fence first target v
D M Sys Visit U V Cc Work Floor Kp Kb Key Get ltac:(lia))|].
split;[exact(resident_getter_rows input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(regions_compose h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qz2a42.

Module Qz2a43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz21dd Qz21df Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz2a42 Qz2448 Qz1f0f Qz219e Qz1d89 Qz12c Qzd Qz45e Qz1a9c Qz200 Qz26 Qzd6c Qz483 Qz1cb5 Qzf33 Qz1e Qze13 Qz13b8 Qz11e9 Qz2ef Qz7ca Qzf0e Qz1d0 Qz130e Qza0 Qz1e3 Qzf Qz15 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_self_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
readable_key bs tx msg fence first s target ->transaction_fields_after_record s tx ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
witness_cache_after_workspaces start ws ->cache_placed s ws bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first) /\
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Work Placed Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys (function_body guestFn_op_selfbalance)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_selfbalance,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\(cache_placed y ws bs /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first) /\
floored_rows y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
assert(RegH:preserves_regions s h bs tx msg fence first).
{ refine(regions_frame s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;unfold gas_cell;now rewrite Mem. }
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Cache.
assert(Id:preserves_regions h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(readable_self_placed input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb
D Sys Site U V Time Floor Order Before After N Lim Ch Th (readable_key_regions bs tx msg fence first s h target RegH TK) FieldsH Work
(conj (cache_placed_eq s h ws bs Eq Placed)(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))))) Run Good)as(Py & Cy & By & _ & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))(conj (conj Py Cy) By)). }
split.
- refine(simple_placed_cache main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first (or_introl eq_refl) At Fetch Ms Fr Lo Gap _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & C0 & _);exact(conj A C0).
- refine(simple_rows_dispatch main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items (or_introl eq_refl) At Fetch Ms N Lo Before After _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & _ & B);exact(conj B A).
Qed.
End Qz2a43.

Module Qz2a44.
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
Import Qz20d0 Qz211f Qz1a5b Qz2119 Qz244b Qz2a43 Qz1f5d Qzd77 Qzd Qz45e Qz200 Qzd9f Qz1bc3 Qzd6c Qz1ae7 Qz1e Qz2c4 Qzfa Qz7ca Qz1d0 Qz1e3 Qzf Qz15.
Import Qz211b Qz260a.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem self_storage_closed input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint (_ & Fields) (Ready & _)
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
destruct(readable_self_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo L0 ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields
Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Work Placed Prefix Live Fetch Call)as((Pt & Ct) & Rows).
exists ws,item,L0;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 Rows)))))).
Qed.
End Qz2a44.

Module Qz2a45.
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
Import Qz156a.
Definition inner_catalog_piece {F}(s:state 64 F)hp bs tx dir parts records zones members index b len:=
(b=bs /\len=80) \/(b=tx /\len=72) \/(exists r,List.In r members /\instance_segments r b len) \/
directory_read_piece s hp dir parts records zones b len \/instance_segments index b len.
Theorem inner_catalog_read_frame {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes:
mapped s ->heap_ptr_at s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
exists parts records zones old fresh index,
let members:=old++fresh in
let reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
catalog_directory s hp dir parts records zones /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
reusable_instance_group s hp reg members /\FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\instance_ready s hp index /\
forall (t:state 64 F) top,heap_ptr_at t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,inner_catalog_piece s hp bs tx dir parts records zones members index b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Ptr Before TxEnd (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & DirAway & IndexAway).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
exists parts,records,zones,old,fresh,index;cbn zeta;refine(conj Dir(conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,contained_word bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,contained_word tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)
by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a)
by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply TxRead;unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(directory_read_piece_origin s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End Qz2a45.

Module Qz2a46.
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
Theorem mixed_indexed_block_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M (h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Row Dst Key Value Run.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
assert(Iother:List.In other(old++fresh))by(apply in_or_app;right;rewrite FreshEq;apply in_elt).
destruct(indexed_peer_query s hp extended peers item other key (proj1(proj1 Group other Iother))Peer ltac:(congruence) ltac:(congruence))as(Fit & Query).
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
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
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
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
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
** split;[intros b len Q;apply DirGap;exact(directory_read_piece_origin s t hp top directory parts more records zones Dir (fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qz2a46.

Module Qz2a47.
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

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qz15e4 Qz18c3 Qz2a46.
Theorem storage_outer_set_return {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped s ->Inv s ->gas_cell s bs 32=Word dst ->gas_cell s tx 32=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
Inv t /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M [G Cat] D S Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[account_index_table]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(bound_block_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(N & Keep).
split;[split;[exact N|exact(mixed_indexed_block_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)]|].
clear B. destruct G as(hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(P:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;apply(early_catalog_fields_from_region_frame s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End Qz2a47.

Module Qz2a48.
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

Import Qz15da Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qz15e4 Qz18c3 Qz2a46.
Import Qz2a47 Qz15e2 Qz844 Qzf20 Qz9b.
Definition merge_record_cells {F}(s:state 64 F)bs tx dst src:=
gas_cell s bs 32=Word dst /\gas_cell s tx 32=Word src.
Lemma insertion_keeps_merge_records {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped s ->Inv s ->merge_record_cells s bs tx dst src ->indexed_row_key s src key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->merge_record_cells t bs tx dst src.
Proof.
intros owns Inv M [G Cat] (D & S) Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[account_index_table]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(bound_block_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(_ & Keep).
destruct G as(h & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & _).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
split;unfold gas_cell;[rewrite(Keep bs 80 _ BO);[exact D|]|rewrite(Keep tx 72 _ TO);[exact S|]];
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma constructor_keeps_merge_records {F}(s t:state 64 F)bs tx msg fence first owns dst src rv:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->merge_record_cells s bs tx dst src ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->merge_record_cells t bs tx dst src.
Proof.
intros M (h & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & _) (D & S) Run.
pose proof(constructor_heap_prefix s t h rv M H Fit Run)as Keep.
split;unfold gas_cell;rewrite Keep;try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qz2a48.

Module Qz2a49.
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

Import Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1507 Qz1565.
Import Qz156a.
Import Qz2a45 Qz176f Qz2a48 Qz15d3 Qz1569 Qzdff Qz1210 Qzd7d Qz15af.
Definition inner_merge_reads {F}(s:state 64 F)hp owns members dir parts records zones ix b len:=
other_segments owns members b len \/directory_read_piece s hp dir parts records zones b len \/instance_segments ix b len.
Theorem inner_merge_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->Inv s ->merge_record_cells s bs tx dst src ->
exists hp old fresh warm parts records zones ix,
let members:=(old++fresh)++warm in let reads:=inner_merge_reads s hp owns members dir parts records zones ix in
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\catalog_directory s hp dir parts records zones /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\reusable_instance_group s hp owns members /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) /\instance_ready s hp ix /\
(forall b len,reads b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall (t:state 64 F) top,heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->contained_word b len a ->memory t a=memory s a) ->
(Inv t /\merge_record_cells t bs tx dst src) /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map [G C] (Ds & Ss).
pose proof G as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(old & fresh & warm & B & T & Warm & RG & Runtime).
destruct(inner_catalog_read_frame s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes Map H ltac:(lia)ltac:(lia) C)
as(parts & records & zones & os' & fs' & ix & Dir & CB & CT & CG & Name & Ready & Catalog).
assert(O:os'=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _))))))))))).
- intros b len [[Owned|(r & I & Seg)]|[Piece|Ix]].
+ exact(Bounds b len Owned).
+ destruct(proj1(proj1 RG r I))as(Base & Width & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg).
+ exact(directory_piece_bounds s hp dir parts records zones Dir b len Piece).
+ destruct Ready as(Base & Width & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span (Globals _ ltac:(cbn;tauto))(Globals (strlit "ts")ltac:(cbn;tauto)) Dom Byte).
intros a [B0|[T0|[M0|(r & b & len & I & Seg & Wd)]]].
+ exact(Out bs 80 a BO B0).
+ exact(Out tx 72 a TO T0).
+ apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold contained_word in *;lia].
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals (strlit "bal_accounts")ltac:(cbn;tauto))(Globals (builder_index_name false)ltac:(cbn;tauto))Dom Byte).
intros b len a [(-> & ->)|[(-> & ->)|[(r & I & Seg)|[Piece|Ix]]]] Wd.
+ exact(Out bs 80 a BO Wd).
+ exact(Out tx 72 a TO Wd).
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I)) Seg))))Wd).
+ exact(Keep b len a(or_intror(or_introl Piece))Wd).
+ exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold gas_cell;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(early_catalog_fields_from_region_frame s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End Qz2a49.

Module Qz2a4a.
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

Import Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1507 Qz1565.
Import Qz156a.
Import Qz2a45 Qz176f Qz2a48 Qz15d3 Qz1569 Qzdff Qz1210 Qzd7d Qz15af.
Import Qz257 Qz2a49 Qz15d9 Qz15dd Qz15d6 Qz15d5.
Local Abbreviation body:=(function_body guestFn_htab_union_into).
Definition inner_table_pair {F}(s:state 64 F)hp regions:=
exists target source,has_word s(strlit "dst")(table_address target) /\has_word s(strlit "src")(table_address source) /\
table_bytes source=table_bytes target /\table_address target<>table_address source /\instance_ready s hp target /\
reusable_instance_group s hp regions [target;source].
Lemma inner_union_read_frame {F}(initial s t:state 64 F)hp regions rv:
mapped initial ->reached Qz15.entry_call initial body s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
inner_table_pair s hp regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
memaddrs t=memaddrs s /\be t=be s /\forall b len a,regions b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M At H A Fit Bounds (dst & src & D & S & Width & Ne & Ready & Group) Run.
destruct(block_union_returns initial s hp regions dst [src] src M At S D (or_introl eq_refl)Width ltac:(intros r [<-|[]];exact Ne)
Bounds t rv H A Fit Ready Group Run)as(top & arrays & P & Al & Span & _ & _ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;refine(conj P(conj Al(conj Span(conj _(conj Dom(conj Byte _)))))).
- intros k InK;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+ exact(direct_union_global_frame s t rv C Run _ (or_introl eq_refl)).
+ exact(direct_union_global_frame s t rv C Run _ (or_intror(or_introl eq_refl))).
+ exact(run_keeps_key _ _ (proj1 union_preserves_directory_name)(body,s) C (proj2 union_preserves_directory_name) _ _ Run).
+ exact(run_keeps_key _ _ (proj1 union_preserves_builder_index)(body,s) C (proj2 union_preserves_builder_index) _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_introl Reg)Cell).
Qed.
End Qz2a4a.

Module Qz2a4b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz12c Qz1bd Qz96.
Import Qz15e8 Qz82b Qz7b2 Qz102a.

Import Qz15ec Qz15ed Qz15ee Qz803 Qz15d8 Qz801 Qz800 Qz1d6 Qz192 Qz15e4.
Import list.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz15ef Qz15ee.
Theorem merge_iteration_key {F}(s t:state 64 F)hp r site args:
mapped s ->reusable_instance_ready s hp r ->has_word s(strlit "outer")(table_address r) ->
lreach merge_iteration s site t ->calls_here site(strlit "htab_set")args ->
exists en key value,state_frame en=state_frame s /\FLOOKUP(locals en)(strlit "bouter")=FLOOKUP(locals s)(strlit "bouter") /\
FLOOKUP(locals en)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
indexed_row_key s(table_address r)key /\lreach get_outer_entry en site t.
Proof.
intros M R Outer At Call;unfold merge_iteration in At.
destruct(lreach_first _ _ _ _ At)as[(EQ & _)|(q & u & E & Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with A:Qz1d0.entry_call s _ _ _ _ _|-_=>destruct(merge_item_arguments s _ _ _ (proj1 M) A)as(-> & tab & i & Bind & T & I)end.
unfold has_word in Outer,Bind;rewrite Outer in Bind;injection Bind as <-.
destruct(iteration_reaches_lookup _ _ _ _ Tail Call)as((w & Guard & NZ) & Reach).
match goal with B:evaluate(item_body,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;
pose proof(pure_frame item_body eq_refl en fin _ (proj1 M) B)as Frame;
pose proof(merge_ready_across_frame s en hp r eq_refl R)as Ready;
pose proof(reusable_group_member_source_view en hp r Ready en eq_refl(fun _ _ _ _ _=>eq_refl))as Rows;
destruct(classified_item_return en fin _ i _ rv T I(classified_row_keys en _ _ Rows) B)as[Empty|(key & value & Full & Row)]
end.
- subst;cbn[merge_item_guard eval set_var set_locals locals empty_item]in Guard;rewrite FLOOKUP_UPDATE in Guard.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as <-;contradiction.
- lazymatch type of Full with ?v=_=>subst v end.
lazymatch type of Reach with lreach _ ?u _ _=>exists u,key,value end.
split;[exact Frame|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Row Reach)]]].
Qed.
End Qz2a4b.

Module Qz2a4c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz102a Qz12c Qz1bd Qz96.
Import Qz15ec Qz15e8 Qzd8d.
Import Qz2a4b Qz15ef Qz15ed.
Theorem iteration_publication {F}(s t:state 64 F)hp r bs tx dst site args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->gas_cell s bs 32=Word dst ->gas_cell s tx 32=Word(table_address r) ->
has_word s(strlit "bouter")dst ->has_word s(strlit "outer")(table_address r) ->
lreach merge_iteration s site t ->calls_here site(strlit "htab_set")args ->
exists key value,has_word t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
gas_cell t bs 32=Word dst /\gas_cell t tx 32=Word(table_address r) /\indexed_row_key t(table_address r)key.
Proof.
intros M H Fit R B T D S Bind Outer At Call.
destruct(merge_iteration_key s t hp r site args M R Outer At Call)as(mid & key & val & Frame & Loc & Item & Key & Reach).
exists key,val.
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact M).
assert(Hm:heap_ptr_at mid hp)by(change(heap_ptr_at(state_frame mid)hp);rewrite Frame;exact H).
assert(Dm:gas_cell mid bs 32=Word dst)by(change(gas_cell(state_frame mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:gas_cell mid tx 32=Word(table_address r))by(change(gas_cell(state_frame mid)tx 32=Word(table_address r));rewrite Frame;exact S).
assert(Row:indexed_row_key mid(table_address r)key)by(change(indexed_row_key(state_frame mid)(table_address r)key);rewrite Frame;exact Key).
exact(merge_lookup_row_at_setter mid t hp r key val bs tx dst site args Mm Hm Fit(merge_ready_across_frame s mid hp r Frame R) B T Dm Sm (eq_trans Loc Bind) Item Row Reach Call).
Qed.
End Qz2a4c.

Module Qz2a4d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz102a Qz12c Qz1bd Qz96.
Import Qz15ec Qz15e8 Qzd8d.
Import Qz2a4b Qz15ef Qz15ed.
Import Qz2a4c Qz15d2.
Definition merge_table_locals {F}(s:state 64 F)bs tx dst src:=
gas_cell s bs 32=Word dst /\gas_cell s tx 32=Word src /\has_word s(strlit "bouter")dst /\has_word s(strlit "outer")src.
Theorem merge_iteration_setter_rows {F}(s t:state 64 F) bs tx msg fence first owns dst src site args target key:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->merge_table_locals s bs tx dst src ->
lreach merge_iteration s site t ->calls_here site(strlit "htab_set")args ->
eval t(Var Local(strlit "bouter"))=Some(ValWord target) ->eval t(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->
gas_cell t bs 32=Word target /\gas_cell t tx 32=Word src /\indexed_row_key t src key.
Proof.
intros M Groups(D & S & Bind & Outer)At Call Target K.
pose proof Groups as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & _).
destruct(runtime_builder_write_counts s bs tx msg fence first owns Groups)as(h & a & r & ac & sc & H' & _ & _ & (_ & Slot) & _ & Ready & _).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-;rewrite S in Slot;injection Slot as ->.
destruct(iteration_publication s t hp r bs tx dst site args M H Fit Ready ltac:(lia)ltac:(lia) D S Bind Outer At Call)
as(k & val & B & Item & Record & Source & Q).
change(has_word t(strlit "bouter")target)in Target;unfold has_word in Target,B;rewrite B in Target;injection Target as <-.
cbn[eval]in K;rewrite Item in K;injection K as <-;auto.
Qed.
End Qz2a4d.

Module Qz2a4e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.


Import Qz15e6 Qz2a47 Qz7f2 Qz7b2 Qz15e4 Qz12c.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qz2a4d Qz2a48 Qz15ef Qz15e2.
Theorem iteration_catalog_writers {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let Stable:=fun st=>Inv st /\merge_record_cells st bs tx dst src in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->merge_table_locals s bs tx dst src ->
catalog_scan_writers merge_iteration s Stable pl bo [strlit "htab_union_into"] ->
catalog_scan_writers merge_iteration s Stable pl bo merge_storage_updates.
Proof.
intros bytes owns Inv Stable Map Gap Begin Binds Union site caller f args body ls rt z v Here Call Allowed Entry Run [Before Cells].
change((bool_decide(f=strlit "htab_new") || (bool_decide(f=strlit "htab_set") || listed_builder_call [strlit "htab_union_into"] f))%bool=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[New|Old].
- apply bool_decide_spec in New;subst f.
pose proof(allcalls_reach _ _ _ _ _ _ Here Call)as Args.
change(List.In args [[panLang.Const(n2w 32);panLang.Const(n2w 8)]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ Here))as Mc.
destruct Entry as(vs & E & Lookup & Tick);cbn[extra.OPT_MMAP eval]in E;injection E as <-.
rewrite(proj1 Mc)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & K & C).
lazymatch type of Run with evaluate(_,?en)=_ => set(entry:=en) in Run end.
assert(EI:Inv entry)by(exact(growing_runtime_catalog_frame caller entry bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(fresh_inner_catalog entry z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v Mc Gap EI K C Run)as(N & Fields).
exact(conj(conj N(constructor_keeps_merge_records entry z bs tx msg fence first owns dst src v Mc(proj1 EI)Cells Run))Fields).
- apply Bool.orb_true_iff in Old as[Setter|U];[apply bool_decide_spec in Setter;subst f|exact(Union site caller f args body ls rt z v Here Call U Entry Run(conj Before Cells))].
pose proof(allcalls_reach _ _ _ _ _ _ Here Call)as Args.
change(List.In args [[destination;addr_key;inner]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ Here))as Mc.
destruct Entry as(vs & E & Lookup & Tick);rewrite(proj1 Mc)in Lookup.
pose proof(merge_table_lookup _ _ _ _ _ _ _ _ setter_decl Lookup)as ->.
destruct(setter_lookup_words _ _ _ Lookup)as(target & key & val & -> & T & K & V).
cbn[extra.OPT_MMAP]in E.
destruct(eval caller destination)as[x|]eqn:D;[|discriminate E].
destruct(eval caller addr_key)as[y|]eqn:Read;[|discriminate E].
destruct(eval caller inner)as[u|]eqn:Value;[|discriminate E];injection E as -> -> ->.
destruct(merge_iteration_setter_rows s caller bs tx msg fence first owns dst src site _ target key Map (proj1 Begin) Binds Here Call D Read)as(B & S & Row).
assert(Id:target=dst)by(destruct Cells as(C0 & _);congruence);subst target.
set(en:=set_locals ls(dec_clock caller)).
assert(EI:Inv en)by(exact(growing_runtime_catalog_frame caller en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(storage_outer_set_return en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI B S Row T K V Run)as(N & Fields).
exact(conj(conj N(insertion_keeps_merge_records en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI Cells Row T K V Run))Fields).
Qed.
End Qz2a4e.

Module Qz2a4f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz102a Qz12c Qz1bd Qz96.
Import Qz15ec Qz15e8 Qzd8d.
Import Qz2a4b Qz15ef Qz15ed.
Import Qz2a4c Qz15d2.
Import Qz13ee.
Lemma merge_iteration_captured_tables {F}(s t:state 64 F)bs tx dst src:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
leaf_table_slot s bs 32 dst ->leaf_table_slot s tx 32 src ->
lreach outer_stage s merge_iteration t ->has_word t(strlit "bouter")dst /\has_word t(strlit "outer")src.
Proof.
intros Bs Ts D S At;unfold outer_stage in At.
destruct(lreach_first _ _ _ _ At)as[(Bad & _)|(q & u & E & Tail)];[discriminate Bad|inversion E;subst].
match goal with Eq:eval s(field_load "ts" 32)=Some _|-_=>rewrite(field_load_value s "ts" tx 32 src Ts S)in Eq;injection Eq as <- end.
destruct(lreach_first _ _ _ _ Tail)as[(Bad & _)|(q1 & u1 & E1 & Path)];[discriminate Bad|inversion E1;subst].
match goal with Eq:eval ?en (field_load "bs" 32)=Some _|-_=>rewrite(field_load_value en "bs" bs 32 dst Bs D)in Eq;injection Eq as <- end.
unfold has_word;split;[rewrite(lreach_lkeep (strlit "bouter")after_outer _ _ _ eq_refl Path)|rewrite(lreach_lkeep(strlit "outer")after_outer _ _ _ eq_refl Path)];
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2a4f.

Module Qz2a50.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz102a Qz12c Qz1bd Qz96.
Import Qz15ec Qz15e8 Qzd8d.
Import Qz2a4b Qz15ef Qz15ed.
Import Qz2a4c Qz15d2.
Import Qz13ee.
Import Qz7f7 Qz7f8 Qz15e1.
Definition is_merge_iteration(p:prog 64):=bool_decide(p=merge_iteration).
Example outer_iteration_check:checked_frame_control is_merge_iteration (fun _=>false)outer_stage=true.
Proof.
set(test:=checked_frame_control is_merge_iteration (fun _=>false)).
assert(D:forall k sh e b,test b=true ->test(Dec k sh e b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(is_merge_iteration _);auto).
assert(W:forall g b,test b=true ->test(While g b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(is_merge_iteration _);auto).
assert(S:forall a b,test a=true ->test b=true ->test(Seq a b)=true)by(intros a b A B;unfold test in *;cbn[checked_frame_control];destruct(is_merge_iteration _);[reflexivity|now rewrite A,B]).
assert(R:forall e,test(panLang.Return e)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(is_merge_iteration _);reflexivity).
do 4 apply D;apply S;[apply W|apply R].
change(test merge_iteration=true).
assert(Y:is_merge_iteration merge_iteration=true)by(apply bool_decide_spec;reflexivity).
unfold test;change((if is_merge_iteration merge_iteration then true else false)=true);now rewrite Y.
Qed.
Lemma outer_iteration_frame {F}(s t:state 64 F)P rv:
code s=guest_table ->lexical_frame outer_stage s P merge_iteration ->
evaluate(outer_stage,s)=(Some(panSem.Return rv),t) ->P(state_frame s) ->P(state_frame t).
Proof.
intros C Step Run Seed.
refine(checked_lexical_frame_control outer_stage s P C is_merge_iteration (fun _=>false) _ _ _ outer_iteration_check s t _ (lr0 _ _) Run Logic.I Seed).
- intros site caller f args body ls rt Here Call Bad;discriminate Bad.
- intros p E;apply bool_decide_spec in E;subst;exact Step.
Qed.
End Qz2a50.

Module Qz2a51.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.


Import Qz15e6 Qz2a47 Qz7f2 Qz7b2 Qz15e4 Qz12c.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qz2a4d Qz2a48 Qz15ef Qz15e2.
Import Qz2a4e Qz2a4f Qz2a50 Qz7f8 Qz15d1 Qz848 Qz84d Qz89e Qzc45 Qz84b.
Definition inner_merge_writers {F}(s:state 64 F) (Inv:state 64 F->Prop)bs tx pl bo:=
forall dst src,leaf_table_slot s bs 32 dst ->leaf_table_slot s tx 32 src ->
forall e,lreach outer_stage s merge_iteration e ->
catalog_scan_writers merge_iteration e (fun st=>Inv st /\merge_record_cells st bs tx dst src) pl bo [strlit "htab_union_into"].
Example merge_iteration_effects:checked_frame_control(fun _=>false)(scan_effects merge_storage_updates)merge_iteration=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_merge_from_inner {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->inner_merge_writers s Inv bs tx pl bo ->
evaluate(outer_stage,s)=(Some(panSem.Return rv),t) ->
Inv t /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map Gap Init Union Run.
pose proof(proj1 Init)as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & _).
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[account_index_table]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(lookup_mixed_catalog_row s bs _ _ br Block B)as(dst & _ & D & _).
destruct(lookup_mixed_catalog_row s tx _ _ tr Tx Tr)as(src & _ & S & _).
set(Stable:=fun st=>Inv st /\merge_record_cells st bs tx(table_address dst)(table_address src)).
set(P:=fun st=>Stable st /\forall a,system_early_catalog_cells pl bo a ->memory st a=memory s a).
assert(Fr:forall x y,state_frame y=state_frame x ->Stable x ->Stable y).
{ intros x y Frame (I & R);split;[exact(growing_runtime_catalog_frame x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes Frame I)|].
change(merge_record_cells(state_frame y)bs tx(table_address dst)(table_address src));rewrite Frame;exact R. }
assert(Seed:P(state_frame s))by(split;[apply(Fr s (state_frame s) eq_refl);exact(conj Init(conj(proj2 D)(proj2 S)))|intros;reflexivity]).
assert(Step:lexical_frame outer_stage s P merge_iteration).
{ intros x y res At Ev Good [Layout Old].
destruct(Fr (state_frame x) x eq_refl Layout)as(Ix & Rec).
destruct(merge_iteration_captured_tables s x bs tx _ _ Bs Ts D S At)as(Bd & Sr).
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ At))as Mx.
assert(Binds:merge_table_locals x bs tx(table_address dst)(table_address src))by(exact(conj(proj1 Rec)(conj(proj2 Rec)(conj Bd Sr)))).
pose proof(iteration_catalog_writers x bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ _ Mx Gap Ix Binds(Union _ _ D S x At))as Writes.
pose proof(catalog_scan_frame_calls merge_iteration x s Stable pl bo merge_storage_updates Fr Writes)as Leaf.
pose proof(scan_calls_from_writers merge_iteration x P merge_storage_updates(proj1 Mx)Leaf)as Env.
exact(checked_lexical_frame_control merge_iteration x P(proj1 Mx)(fun _=>false)(scan_effects merge_storage_updates) Env
ltac:(intros q X;discriminate X) merge_iteration merge_iteration_effects x y res (lr0 _ _) Ev Good(conj Layout Old)). }
destruct(outer_iteration_frame s t P rv(proj1 Map) Step Run Seed)as(L & Keep).
exact(conj(proj1(Fr (state_frame t) t eq_refl L))Keep).
Qed.
End Qz2a51.

Module Qz2a52.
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

Import Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1507 Qz1565.
Import Qz156a.
Import Qz2a45 Qz176f Qz2a48 Qz15d3 Qz1569 Qzdff Qz1210 Qzd7d Qz15af.
Import Qz2a49 Qz2a4a Qz2a51 Qz144c Qz2a50 Qz7fb Qz7b2 Qz10bb Qz15e3 Qz9f1 Qz1029 Qz30f Qz15e1.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition inner_merge_entry_pairs {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:=
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
(forall u,reached outer_stage s union_body u ->Inv u ->
forall hp old fresh warm parts records zones ix,
heap_ptr_at u hp ->catalog_directory u hp dir parts records zones ->
List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row u tx)tx_rows fresh ->
List.Forall2(represents_block_row u msg)message_access_rows warm ->
reusable_instance_group u hp owns((old++fresh)++warm) ->
FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->
inner_table_pair u hp(inner_merge_reads u hp owns((old++fresh)++warm)dir parts records zones ix)).
Theorem inner_merge_writers_from_pairs {F}(initial s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped initial ->reached Qz15.entry_call initial outer_stage s ->
inner_merge_entry_pairs s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ->
inner_merge_writers s Inv bs tx pl bo.
Proof.
intros bytes owns Inv Map Root Pairs dst src D S e At site caller f args body ls rt z v Here Call One Entry Run [I Rec].
change ((bool_decide(f=strlit "htab_union_into") || false)%bool=true) in One.
rewrite Bool.orb_false_r in One;apply bool_decide_spec in One;subst f.
pose proof(lreach_reached _ _ _ _ At)as A.
pose proof(reached_trans _ _ _ _ _ _ A(lreach_reached _ _ _ _ Here))as C.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ C Call Entry)as U.
pose proof(path_code _ _ (proj1 Map) _ _ (reached_trans _ _ _ _ _ _ Root C))as Code.
destruct Entry as(vs & E & Lookup & Tick);rewrite Code in Lookup.
pose proof(merge_table_lookup _ _ _ _ _ _ _ _ union_decl Lookup)as ->.
set(en:=set_locals ls(dec_clock caller))in *.
pose proof(reached_trans _ _ _ _ _ _ Root U)as Site.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(EI:Inv en)by(exact(growing_runtime_catalog_frame caller en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)).
destruct(inner_merge_snapshot en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src M EI Rec)
as(hp & old & fresh & warm & parts & records & zones & ix & H & Al & Fit & Dir & B & T & W & Group & Name & Ready & Bounds & Restore).
destruct(inner_union_read_frame initial en z hp _ v Map Site H Al Fit Bounds
(Pairs en U EI hp old fresh warm parts records zones ix H Dir B T W Group Name Ready) Run)
as(top & Last & Align & Span & Names & Dom & Byte & Read).
exact(Restore z top Last Align Span Names Dom Byte Read).
Qed.
End Qz2a52.

Module Qz2a53.
Import Qz2ef.
Import Qz50f.
Import Qzd7d Qz19cd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import panLang.
Import Qz15d3 Qz144e Qz1454 Qz144c Qz144d Qz822 Qzc7 Qz459 Qz2c1.

Import Qz9a7 Qz351 Qz19c8 Qz15e0 Qz2a52 Qz2a51 Qzd80 Qzd77.

(* Reuse the exact state reached by the row proof.  The storage directory
   remains empty through all five direct unions when the source list is nil. *)
Theorem routed_catalog_merge {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz15.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
w2n msg+176<=w2n packet ->Inv x ->
(withdrawal_empty_outer y \/inner_merge_entry_pairs y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->
Inv z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 Inner.
pose proof(reached_trans _ _ _ _ _ _ At(route_reaches _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right direct_union_order]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(union_entry initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(direct_growing_catalog_union initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto) G0 R1)as(G1 & K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(union_entry initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(direct_growing_catalog_union initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto) G1 R2)as(G2 & K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(union_entry initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(direct_growing_catalog_union initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto) G2 R3)as(G3 & K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(union_entry initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(direct_growing_catalog_union initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto) G3 R4)as(G4 & K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(union_entry initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(direct_growing_catalog_union initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto) G4 R5)as(G5 & K5).
assert(Tail:Inv z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory u5 a).
{ destruct Inner as[Empty|Pairs].
- pose proof(empty_outer_tail_frame u5 z ret Empty Run)as Eq.
split;[exact(growing_runtime_catalog_frame u5 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq G5)|].
intros a _;exact(f_equal(fun st=>memory st a)Eq).
- exact(storage_merge_from_inner u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
(path_mapped _ _ _ _ M Site) Room G5
(inner_merge_writers_from_pairs initial u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop M Site Pairs) Run). }
destruct Tail as(Final & K);split;[exact Final|].
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.
End Qz2a53.

Module Qz2a54.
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
Import Qz1a0c Qz1529 Qz1505 Qz9a8 Qz850 Qz1774 Qz152c Qze0e Qz1501.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->scan_table_descriptor_words s t tx.
Proof. unfold scan_table_descriptor_words,gas_cell;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:
scan_table_descriptor_words s u tx ->scan_table_descriptor_words u t tx ->scan_table_descriptor_words s t tx.
Proof.
intros (A & Fields)(B & Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.

Theorem code_lookup_scan_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\forall b len a,owns b len ->contained_word b len a ->
(w2n a+8<=w2n key \/w2n key+52<=w2n a) ->memory t a=memory s a.
Proof.
intros base owns key M Sk (Before & After) Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & _)|(u & mid & At & K & G & D & B & Write & Mark & Final & _)].
- pose proof(f_equal fst Same:memory t=memory s)as E;split;[now apply scan_words_same_memory|intros;now rewrite E].
- pose proof(registered_scan_scratch_frame s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write)as Iu.
pose proof(scan_descriptor_scratch_frame s u bs tx msg fence first owns key 52 (proj1 Inv) Own ltac:(lia) ltac:(lia) Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(registered_scan_tables_frame u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Fields:field_table_entry en transaction_code tx (table_address q) key).
{ split;[change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(state_frame en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(code_set_scan_field_words en fin bs pl rows n bo arr tx log buf msg fence first packet stop r (ex_intro _ tx(ex_intro _ (table_address q)(ex_intro _ key Fields))) Me (proj1 Ie) Ev)as(Head & Keep).
pose proof(f_equal (@memory 64 F) Entry:memory en=memory u)as A.
pose proof(f_equal (@memory 64 F) Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
split.
+ eapply scan_words_trans;[exact Prefix|];eapply scan_words_trans;[exact(scan_words_same_memory u en tx A)|].
eapply scan_words_trans;[exact Head|apply scan_words_same_memory;exact(eq_trans E Z)].
+ intros b len a O Cell Away;rewrite E,Z,(Keep b len a O Cell),A;exact(Write a Away).
Qed.
End Qz2a54.

Module Qz2a55.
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
Import Qz1a0c Qz1529 Qz1505 Qz9a8 Qz850 Qz1774 Qz152c Qze0e Qz1501.
Import Qz2a54 Qz15af Qz15b0 Qzd78.
Theorem initialized_code_lookup_scan_fields input ctxt s0 k out s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body s ->
storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\forall a,
((88<=w2n a /\w2n a+8<=w2n bs) \/ system_early_catalog_cells pl bo a) ->memory t a=memory s a.
Proof.
intros owns D start Root Site Ord Low PL BO BOend Init Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Root Site)as(owner & B & Key).
destruct(proj1 Init)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
destruct(code_lookup_scan_words s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Ms Key Ord Low Init Run)as(Header & Keep).
split;[exact Header|intros a [Older|Field]];destruct Ord as(Before & After).
- apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
+ left;lia.
- destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf) tx a ltac:(pose proof(w2n_lt bs);lia) BOend Field)as(b & len & R & W).
exact(Keep b len a(or_introl(or_introl(or_introl R))) W (proj2(early_system_cells_outside_scratch pl bs (block_key_address bs) bo PL ltac:(lia) BO BOend a Field))).
Qed.
End Qz2a55.

Module Qz2a56.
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
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz1e6d Qz146e Qz13fb.
Import Qz266d Qz1a20 Qz1554 Qz13f7 Qz13fa Qz1480.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import alignment.
Import Qz18cb Qz19cc Qz1a21 Qz266e.
Import Qz19d2 Qz266f.
Theorem initialized_account_index_observations input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->Tables en ->
aligned 3 buf ->index_message_separation en msg ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t /\index_message_separation t msg) /\index_scan_observations en t tx(index_scan_word owns lo bs arr buf).
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=index_scan_word owns lo bs arr buf).
set(Inv:=fun u=>(Tables u /\index_message_separation u msg) /\index_scan_observations en u tx wanted).
assert(Transfer:forall u v,state_frame v=state_frame u ->Inv u ->Inv v)by(intros u v E ((Tu & Su) & O);exact(conj(conj(Frame u v E Tu)(index_separation_same_frame u v msg E Su))(scan_observations_trans en u v tx wanted O(scan_observations_same_frame u v tx wanted E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
apply(Transfer (state_frame t) t (eq_sym(Id t))).
refine(account_index_from_miss en buf Inv Me _ _ t ret KB (Transfer en _ (Id en) (conj(conj Init Stable)(scan_observations_same_frame en en tx wanted eq_refl))) Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as((Ta' & Sa) & O).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb & Fd & Words).
split;[exact(conj Tb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(scan_observations_trans en a b tx wanted O);split;[exact Fd|intros w (_ & _ & _ & Away & _);exact(Words w Away)].
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1 Init) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),
<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en (builder_read_bind false)a)in Reach.
pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as((Ta' & Sa) & O).
split;[exact(initialized_separated_account_miss input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(scan_observations_trans en a b tx wanted O(initialized_account_miss_fields input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End Qz2a56.

Module Qz2a57.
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
Import Qz19ca Qz2a55 Qz1a0d Qzd81 Qzd80 Qz12c Qzd77 Qzd7d Qzb Qz7b0 Qz1480 Qz10bb Qz7b1 Qz15af Qz14a5 Qz1dd Qz1029 Qz7f8 Qz12f2 Qzc4 Qz96 Qz1529 Qz19c9 Qzdff Qz18c1 Qz1d0.
Import alignment.
Import Qz2a56 Qz19d2 Qz18cb Qz19cc Qz266c Qz1521 Qz151d Qz151b Qz13fb Qz13fa Qz9f8 Qz45e Qz7ca Qza14 Qzc81.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Lemma account_index_entry_frame {F}(initial x en:state 64 F):
code initial=guest_table ->reached Qz15.entry_call initial account_scan_body x ->reached account_scan_body x index_body en ->state_frame en=state_frame x.
Proof.
intros C Start At.
destruct(scoped_account_index_caller account_scan_body initial x en eq_refl eq_refl C Start At)as(caller & addr & Call & In & Arg & Entry).
destruct(scoped_scan_index_item_path account_scan_body initial x caller addr iteration_index_scope C Start Call In)
as(b & item & finish & aw & i & value & Iter & Aw & T & I & Item & Origin & Exit).
pose proof(iteration_no_reentry x b (path_code _ _ C _ _ Start) Iter)as ->;congruence.
Qed.
End Qz2a57.

Module Qz2a58.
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
Import Qz18cb Qz19cc Qz1e3f Qz18e4.
Theorem code_lookup_index_separation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(body,s)=(Some(panSem.Return rv),t) ->index_message_separation t msg.
Proof.
intros base owns key M Sk (Before & After) Early Inv Stable Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation u msg ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->index_message_separation v msg).
{ intros u v Tu Su Mem G D B;apply(storage_key_index_separation u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Tu Su(conj Before After)Early G D B);intros;now rewrite Mem. }
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t Inv Stable (f_equal fst Same)(f_equal snd Same) Dom Byte).
- pose proof(registered_scan_scratch_frame s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write)as Iu.
pose proof(storage_key_index_separation s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Inv Stable(conj Before After)Early G D B Write)as Su.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(registered_scan_tables_frame u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,query_words key(record_key_size spec)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx b len /\contained_word b len a).
{ intros a (j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address key 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(registered_transaction_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec (table_address q) key (n2w 1) r Me Ie Member ltac:(cbn;tauto) Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia) Query Tab Key Val Ev)as Done.
pose proof(registered_scan_tables_frame fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
pose proof(registered_transaction_set_separation en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec (table_address q) key (n2w 1) r Ie (index_separation_same_frame u en msg Entry Su) Member Bound Me Tab Key Val Ev)as Sf.
exact(Frame mid t End (index_separation_same_frame fin mid msg Exit Sf) (f_equal fst Final)(f_equal snd Final) Dom Byte).
Qed.
End Qz2a58.

Module Qz2a59.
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
Import Qz19ca Qz2a55 Qz1a0d Qzd81 Qzd80 Qz12c Qzd77 Qzd7d Qzb Qz7b0 Qz1480 Qz10bb Qz7b1 Qz15af Qz14a5 Qz1dd Qz1029 Qz7f8 Qz12f2 Qzc4 Qz96 Qz1529 Qz19c9 Qzdff Qz18c1 Qz1d0.
Import alignment.
Import Qz2a56 Qz19d2 Qz18cb Qz19cc Qz266c Qz1521 Qz151d Qz151b Qz13fb Qz13fa Qz9f8 Qz45e Qz7ca Qza14 Qzc81.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz2a57 Qz2a58.
Import Qz171 Qzbf Qz257.
Example account_scan_normal_fallthrough:falls_through account_scan_body=true.
Proof. reflexivity. Qed.
Example account_scan_key_scope:keeps_key builder_key after_builder_name builder_incorporation_call=true.
Proof. reflexivity. Qed.
End Qz2a59.

Module Qz2a5a.
Import Qz84b.
Import panLang.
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
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a20 Qz13f7 Qz1a21 Qz1774 ProtectedGlobal Qzd80 Qzdff Qz84d Qzd78 Qzd7b Qz848.
Import Qz1a22 Qzf0f Qz145a.
Import Qz1a23 Qz795.
Import Qz1a25 Qz197e Qz1a19 Qz1210.
Theorem code_lookup_workspace_coverage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf packet stop msg fence first rv (X Y:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->storage_key_order bs tx ->
runtime_tables_owning s bs tx msg fence first owns ->covers_runtime_lookup s bs tx msg owns X ->
(forall b len,X b len ->Y b len) ->protected_account_read_mark t bs tx Y ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->covers_runtime_lookup t bs tx msg owns Y.
Proof.
intros owns key M Sk (Before & After) (hp & old & fresh & warm & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & B & T & W & Gr & ND & Bounds) Cov Ext Mark Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & r & ys & Eq & Slot & Wd & Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R & Apart).
assert(KeyReg:owns key 64)by(left;left;apply Qze0e.active_key_region).
assert(Safe:forall p size,instance_segments r p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size KeyReg S);unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx key r rv M H A Max Sk ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) Ts Slot R Safe Run)as(_ & _ & Keep).
assert(KeptWord:forall p size off,owns p size ->segment_apart p size key 52 ->off+8<=size ->gas_cell t p off=gas_cell s p off).
{ intros p size off Own Gap Off;destruct(Bounds p size Own)as(L & Size & End).
unfold gas_cell;apply(Keep p size);try assumption;[intros c k S;exact(Apart p size c k Own S)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(TxReg:owns tx 72)by(left;left;right;auto).
assert(TxWord:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off)by(intros;apply(KeptWord tx 72);[exact TxReg|unfold segment_apart;lia|assumption]).
refine(lookup_coverage_row_changes s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply(KeptWord bs 80);[left;left;left;left;auto|unfold segment_apart;lia|].
apply in_app_or in J as[J|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;apply TxWord;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate || reflexivity.
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Own)as(L & Size & End).
unfold gas_cell;apply(Keep fence (w2n first-w2n fence));try assumption;[unfold segment_apart;lia|intros c k S;exact(Apart _ _ c k Own S)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(table_address p=table_address r))as[Same|Different].
+ right;apply(proj2 Mark top q Pt Q);rewrite TxWord by lia;pose proof(proj2 Slot)as S;change(gas_cell s tx 40=Word(table_address r))in S;congruence.
+ left;apply(unchanged_row_header_identity s t hp top p q (proj1(proj1 Gr p Ip)) Q Addr).
intros a Cell;assert(Header:instance_segments p(table_address p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base & Width & Stride & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Stride _ _ Header)as(L & Size & End).
apply(Keep (table_address p)88);try assumption.
* pose proof(proj2(proj1 Gr p Ip) key 64 _ _ KeyReg Header);unfold segment_apart in *;lia.
* intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence) _ _ c k Header S).
Qed.
End Qz2a5a.

Module Qz2a5b.
Import panLang.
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
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a20 Qz13f7 Qz1a21 Qz1774 ProtectedGlobal Qzd80 Qzdff Qz84d Qzd78 Qzd7b Qz848.
Import Qz1a22 Qzf0f Qz145a.
Import Qz1a23 Qz795.
Local Definition code_read_names_here:=Eval vm_compute in grow_preparation 12 [strlit "get_code"].
Local Definition code_read_name f:=existsb(fun g=>bool_decide(f=g))code_read_names_here.
Local Example code_preserves_index:
forallb(Qz257.entry_ok(builder_index_name false)code_read_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)code_read_name body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem account_code_retains_index_coverage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
account_index_tables_covered s bs X ->account_index_tables_covered t bs X.
Proof.
intros owns key M Sk (Before & After) Early Initial Run Cover.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & r & ys & Eq & Slot & W & Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(R:instance_ready s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(MemberB:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B MemberB)as(xs0 & q & ys0 & EQ & QB & QW & QS).
assert(Old:List.In q old)by(rewrite EQ;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
pose proof(Strong q InQ(or_introl Old))as Q.
destruct Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,instance_segments r p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qze0e.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx key r rv M H A Max Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot (fresh_instance_is_reusable s hp r R) Safe Run)as(_ & _ & Keep).
assert(Ne:table_address r<>table_address q).
{ intros E;pose proof(reusable_address_unique s hp hp r q (proj1(proj1 G r InR))(proj1(proj1 G q InQ)) E)as Id.
change(table_bytes r=52)in W;change(table_bytes q=20)in QW;congruence. }
assert(QH:instance_segments q(table_address q)88)by(left;auto).
assert(IH:instance_segments ix(table_address ix)88)by(left;auto).
eapply(account_index_covered_words s t hp bs q ix X);[exact H|exact Q|exact Ready|exact(proj2 QB)|exact Name| |exact(run_keeps_key _ _ (proj1 code_preserves_index)(_,s)(proj1 M)(proj2 code_preserves_index)_ _ Run)| | |exact Cover].
- assert(Reg:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bs 80)by(left;left;auto).
pose proof(Bounds bs 80(or_introl(or_introl Reg)))as Low.
unfold gas_cell;apply(Keep bs 80);try lia;[unfold segment_apart;lia|intros c k S;exact(Apart bs 80 c k Reg S)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia].
- intros a InA;pose proof(instance_span s hp q _ _ Q QH)as Span;pose proof(proj1 Q)as Low.
pose proof(proj2(proj1 G q InQ) key 64 _ _ ltac:(apply Qze0e.active_key_region) QH)as Gap.
apply(Keep (table_address q) 88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold segment_apart in *;lia|intros c k S;exact(proj2 G r q InR InQ Ne _ _ c k QH S)|exact InA].
- intros a InA;pose proof(instance_span s hp ix _ _ Ready IH)as Span;pose proof(proj1 Ready)as Low.
apply(Keep (table_address ix) 88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold segment_apart;lia| |exact InA].
intros c k S;pose proof(IXapart c k _ _ (or_intror(or_intror(ex_intro _ r(conj InR S)))) IH);unfold segment_apart in *;lia.
Qed.
End Qz2a5b.

Module Qz2a5c.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qz156a Qz89e Qzc45 Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qz848 Qzd7b Qzdff Qzf20 Qz176c.
Import Qzd8d Qza0f Qzf12 Qz1a0b Qza01.
Import Qz1a19 Qz1775.
Lemma protected_read_mark_observation {F}(s t:state 64 F)bs tx msg fence first owns X:
runtime_tables_owning s bs tx msg fence first owns ->
transaction_row_observation s t tx(Build_record_table 40 52 56 8) ->
protected_account_read_mark s bs tx X ->protected_account_read_mark t bs tx X.
Proof.
intros(hp & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tr & _ & G & _)(Slot & Fields)(Key & Cover).
split;[exact Key|];intros top q Qt Rq Fq b len Piece.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & r & ys & Eq & Bind & _).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R;pose proof(proj2 Bind)as Fr.
change(gas_cell s tx 40=Word(table_address r))in Fr;change(gas_cell t tx 40=gas_cell s tx 40)in Slot.
assert(Addr:table_address q=table_address r)by congruence.
assert(D:read_table_instance t(table_address r)=read_table_instance s(table_address r)).
{ unfold read_table_instance,read_table_word;repeat rewrite(Fields _ Fr)by(cbn;tauto);reflexivity. }
assert(Q:q=r)by(rewrite <-(read_reusable_instance t top q Rq),Addr,D;exact(read_reusable_instance s hp r R)).
subst q;exact(Cover hp r H R Fr b len Piece).
Qed.
End Qz2a5c.

Module Qz2a5d.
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
Import Qz144a Qzd7a Qz84d.
Import Qz1775 Qz848 Qz89e.
Theorem block_set_peer_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv peer:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
List.In peer tx_rows ->List.In spec(block_rows++[account_index_table]) ->gas_cell s bs(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
transaction_row_observation s t tx peer /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros base owns InP;pose proof(tx_row_offset_fit peer InP)as Fit;intros InSpec Field T K V M Tables Run.
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct(row_binding_member s bs _ _ spec Old InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(reusable_set_segment s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(apart_as_segments _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold gas_cell;apply(Keep tx 72);[left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff.
destruct(row_binding_member s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(gas_cell s tx(record_offset peer)=Word(table_address r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:table_address q<>table_address r).
{ intro E;rewrite Eq in Unique;repeat rewrite <-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fs++ws))(table_address q)Unique).
rewrite <-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:instance_segments r (table_address r)88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold gas_cell;eapply(reusable_set_segment s t hp q key val rv Ready H Max M T K V Run (table_address r)88 _ Low Len Hi (proj1(apart_as_segments _ _)Apart _ _ Seg)).
unfold contained_word;assert(off+8<=88)by(cbn in InOff;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2a5d.

Module Qz2a5e.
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
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qzb.
Import Qz19d1 Qz176a.
Import Qz1775 Qz848 Qz89e Qz2a5d.
Theorem registered_read_mark_peer_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret peer:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
List.In peer tx_rows ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
transaction_row_observation s t tx peer /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns InPeer M Inv Addr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
destruct(block_set_peer_fields en fin bs pl rows n bo arr tx log buf msg fence first packet stop account_index_table _ addr (n2w 1) rv peer InPeer Member D T K V Me (proj1 Ie) Body)as((Aw & Fields) & Kept).
split.
- split.
+ change(gas_cell(state_frame t)tx(record_offset peer)=gas_cell(state_frame s)tx(record_offset peer));rewrite Exit,<-Entry;exact Aw.
+ intros aw AwSlot off I;change(gas_cell(state_frame t)aw off=gas_cell(state_frame s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(gas_cell(state_frame en)tx(record_offset peer)=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End Qz2a5e.

Module Qz2a5f.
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
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qz18cb Qz18e5.
Import Qz176a Qzdff Qzf0f Qzb Qz12c Qz96 Qz847 Qzd7b.
Import Qz1775 Qz848 Qz89e.
Theorem account_witness_peer_fields input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv peer:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
transaction_row_observation en last tx peer /\forall b len a,owns b len ->contained_word b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns InP;pose proof(tx_row_offset_fit peer InP)as Fit;intros D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
split.
- split.
+ unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros aw Slot off InOff.
destruct(row_binding_member en tx _ _ peer Tr InP)as(xs & q & ys & Eq & (_ & Field) & W & Stride).
change(gas_cell en tx(record_offset peer)=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V & Wd & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
destruct(reusable_table_contents_segments en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold segment_apart in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B [L0 E] Lo;destruct(Bounds b len B)as(_ & _ & End);apply Old;lia.
Qed.
End Qz2a5f.

Module Qz2a60.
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
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz18cb Qz19cc Qz1a2c Qz1a29 Qz18e6 Qz18c1 Qzd0f.
Import Qz1a2d Qz1a2e Qz176a.
Import Qz1775 Qz848 Qz89e Qz2a5e Qz2a5f.
Theorem initialized_prior_account_peer_fields input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
transaction_row_observation s t tx peer /\forall b len a,owns b len ->contained_word b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns InPeer D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[split|].
+ exact(f_equal(fun z=>gas_cell z tx(record_offset peer))Eq).
+ intros q Sq off O;exact(f_equal(fun z=>gas_cell z q off)Eq).
+ intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(registered_read_mark_peer_fields en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv peer InPeer Me Te In Exec)as((Aw & Fields) & MarkW).
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(account_witness_peer_fields input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer InPeer D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P
(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf) RunW ltac:(lia))as((Bw & Later) & WitW).
assert(Bf:gas_cell before tx(record_offset peer)=gas_cell fin tx(record_offset peer))by(exact(f_equal(fun z=>gas_cell z tx(record_offset peer))Next)).
split;[split|].
+ change(gas_cell(state_frame t)tx(record_offset peer)=gas_cell(state_frame s)tx(record_offset peer));rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+ intros q Sq off O;change(gas_cell(state_frame t)q off=gas_cell(state_frame s)q off);rewrite Exit,<-Entry.
assert(Se:gas_cell en tx(record_offset peer)=Word q)by(change(gas_cell(state_frame en)tx(record_offset peer)=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>gas_cell z q off)Next)(Fields q Se off O))).
+ intros b len a Own Cell Lo;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End Qz2a60.

Module Qz2a61.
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
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz15 Qz176a Qz96 Qza0 Qz2ef.
Import Qz1775 Qz848 Qz89e.
Theorem index_allocation_peer_fields {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv spec:
List.In spec tx_rows ->
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial(index_record_alloc false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(index_record_alloc false,s)=(Some(panSem.Return rv),t) ->
transaction_row_observation s t tx spec /\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128 /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros Member;pose proof(tx_row_offset_fit spec Member)as Fit;intros M Base Root Low Before Hi Align KB (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Run.
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/(b=n2w 88 /\k=prefix)).
assert(IdxEnd:w2n(table_address index)+88<=w2n hp)by(exact(proj2(instance_span s hp index _ _ Ready (or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index)by(intros b k q m [[A|(-> & ->)]|A] Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(instance_span s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & _ & _ & _ & _ & _ & _ & Words).
split.
- split.
+ unfold gas_cell;apply(Words tx 72);[left;right;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ intros aw Slot off In.
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & Eq & (_ & Field) & W & Str).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
assert(Pin:pinned(table_address q)88)by(left;right;right;exists q;auto).
destruct(Range _ _ (or_introl Pin))as(_ & _ & End).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
unfold gas_cell;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q) _ _ _ _ Own Seg);[right|left];lia.
- intros a Lo [End|(End & Outside)].
+ apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+ apply(Words(n2w 88)prefix);[right;auto|unfold contained_word,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qz2a61.

Module Qz2a62.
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
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz1e6d Qz146e Qz13fb.
Import alignment.
Import Qz18cb Qz19cc Qz1a1d Qz1e6e Qz1e6f Qz45f.
Import Qz19d2 Qz1a1e Qz1e70.
Import Qz1775 Qz848 Qz89e Qz2a60 Qz2a61.
Theorem initialized_account_miss_peer_fields input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->transaction_row_observation s t tx peer.
Proof.
intros owns Tables InPeer D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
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
destruct(initialized_prior_account_peer_fields input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia))as(Rd & Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
destruct(index_allocation_peer_fields start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret peer InPeer M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Frame m a After Ready) Alloc)as(Ad & Aw).
exact(transaction_row_trans s g t tx peer(transaction_row_same_frame s g tx peer En)(transaction_row_trans g m t tx peer Rd(transaction_row_trans m a t tx peer(transaction_row_same_frame m a tx peer After)(transaction_row_trans a z t tx peer Ad(transaction_row_same_frame z t tx peer Exit))))).
Qed.
End Qz2a62.

Module Qz2a63.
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
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz1e6d Qz146e Qz13fb.
Import Qz266d Qz1a20 Qz1554 Qz13f7 Qz13fa Qz1480.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import alignment.
Import Qz18cb Qz19cc Qz1a21 Qz266e.
Import Qz19d2 Qz266f.
Import Qz848 Qz89e Qz1775 Qz2a62 Qzd79 Qzd78 Qzd77 Qz96.
Theorem initialized_account_index_peer input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->Tables en ->
aligned 3 buf ->index_message_separation en msg ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t /\index_message_separation t msg) /\transaction_row_observation en t tx peer.
Proof.
intros owns Tables InPeer D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>(Tables u /\index_message_separation u msg) /\transaction_row_observation en u tx peer).
assert(Transfer:forall u v,state_frame v=state_frame u ->Inv u ->Inv v)by(intros u v E ((Tu & Su) & O);exact(conj(conj(Frame u v E Tu)(index_separation_same_frame u v msg E Su))(transaction_row_trans en u v tx peer O(transaction_row_same_frame u v tx peer E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
apply(Transfer (state_frame t) t (eq_sym(Id t))).
refine(account_index_from_miss en buf Inv Me _ _ t ret KB (Transfer en _ (Id en) (conj(conj Init Stable)(transaction_row_same_frame en en tx peer eq_refl))) Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as((Ta' & Sa) & O).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb & Fd & Words).
split;[exact(conj Tb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(transaction_row_trans en a b tx peer O).
assert(Own:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
exact(transaction_row_scratch_frame a b bs tx msg fence first owns buf 64 peer InPeer (proj1 Ta') Own ltac:(lia) Hi Words).
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1 Init) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),
<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en (builder_read_bind false)a)in Reach.
pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as((Ta' & Sa) & O).
split;[exact(initialized_separated_account_miss input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(transaction_row_trans en a b tx peer O(initialized_account_miss_peer_fields input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End Qz2a63.

Module Qz2a64.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz1e3 Qz1a0 Qz9c Qzb0.
Import Qz197 Qz13f6 Qzc41 Qz1e2 Qz1d0 Qz1dd.
Import Qzc0 Qz13f7 Qz8e Qzd9 Qz256 Qzf08.
Import Qz13f8 Qz481 Qz822 Qz2ef.
Import Qz13f9 Qz13fa Qz7b2 Qz498.
Import Qz1472 Qz1473 Qz146e Qz82b Qz1d1.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition pending_builder_index_post p:=forall s t rv,reached index_body start p s ->has_word s(strlit "kb")buf ->
P(state_frame s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(state_frame t).
Hypothesis Hit:forall u,P u ->Q u.
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,index_key_piece p ->reached index_body start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t).
Hypothesis Miss:pending_builder_index_post(builder_read_bind storage).
Lemma builder_index_key_post p q:index_key_piece p ->falls_through p=true ->pending_builder_index_post q ->pending_builder_index_post(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(returning_sequence _ _ _ _ _ Fall Run)as(mid & Put & Tail).
destruct(Key p s mid Piece (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) K Put Live)as(L & G).
apply(Next mid t rv (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold has_word;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma builder_index_lookup_post retshape args g e:
pending_builder_index_post(DecCall(strlit "m")retshape(strlit "htab_get")args (Seq(If g(panLang.Return e)Skip)(builder_read_bind storage))).
Proof.
intros s t rv At K Live Run;destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(path_code _ _ (proj1 M) _ _ At)in Look;lookup_merge_table_body Look (function_body guestFn_htab_get).
pose proof(get_return_frame _ mid val (path_code _ _ (proj1 M) _ _ Enter) Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by(exact Frame);rewrite Exit.
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit & Body)].
- rewrite H,Fr;now apply Hit.
- apply(Miss pre last rv Visit);[unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.

Theorem builder_index_miss_post {F}storage(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop):
(forall u,P u ->Q u) ->mapped start ->
(forall p s t,index_key_piece p ->reached(builder_index_body storage)start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t)) ->
pending_builder_index_post storage start buf P Q (builder_read_bind storage) ->
forall t rv,FLOOKUP(globals start)builder_key=Some(ValWord buf) ->
P(state_frame start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->Q(state_frame t).
Proof.
intros Hit M Key Miss t rv B Live Run.
assert(At:reached (builder_index_body storage) start (builder_index_body storage) start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
all:rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
all:change(FLOOKUP(globals start)builder_key=Some x)in Read;rewrite B in Read;injection Read as <-.
all:rewrite Final;change(Q(state_frame last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>
lazymatch type of Miss with pending_builder_index_post ?mode _ _ _ _ _=>
assert(Prefix:pending_builder_index_post mode start buf P Q q);
[|exact(Prefix en last rv Visit (bind_same _ _ _) Live Tail)]end end.
all:repeat first[solve[eapply builder_index_lookup_post;[exact Hit|exact M|exact Miss]]|
eapply builder_index_key_post;[exact Key|unfold index_key_piece;auto 6|reflexivity|]].
Qed.
End Qz2a64.

Module Qz2a65.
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
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a20 Qz13f7 Qz1a21 Qz1774 ProtectedGlobal Qzd80 Qzdff Qzf0f Qz84d Qzd78 Qzd7b Qz848.
Import Qz1a22.
Theorem account_key_keeps_index_coverage {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->forall X,account_index_tables_covered s bs X ->account_index_tables_covered t bs X.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Plain as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Rest).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,instance_ready s hp r ->(forall b len,instance_segments r b len ->segment_apart buf 64 b len) ->read_table_instance t(table_address r)=read_table_instance s(table_address r)).
{ intros r Rdy A;assert(S:instance_segments r(table_address r)88)by(left;auto).
pose proof(instance_span s hp r _ _ Rdy S)as(_ & End);specialize(A _ _ S).
assert(W:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address r)off=gas_cell s(table_address r)off).
{ intros off O;unfold gas_cell;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);unfold segment_apart in A;lia. }
unfold read_table_instance,read_table_word;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,instance_ready s hp q /\table_address q=table_address r /\(gas_cell s bs 72=Word(table_address q) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q))) /\(forall b len,instance_segments q b len ->segment_apart buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(gas_cell s bs 72=Word(table_address q))in S.
assert(Kept:gas_cell t bs 72=gas_cell s bs 72)by(unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ (or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ) buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q & Q & Id & Old & Away).
assert(E:r=q)by(rewrite <-(read_reusable_instance t h r(fresh_instance_is_reusable t h r Rt)),<-Id,(Same q Q Away);exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End Qz2a65.

Module Qz2a66.
Import Qz1a40.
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
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a20 Qz13f7 Qz1a21 Qz1774 ProtectedGlobal Qzd80 Qzdff Qzf0f Qz84d Qzd78 Qzd7b Qz848.
Import Qz1a22 Qz1a3e Qz1a39 Qz1a42 Qz1a3c Qz769 Qz14fe.
Theorem account_index_key_indexed_scan {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->account_index_tables_covered s bs X ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
named_storage_index_span s dir buf ->evaluate(p,s)=(None,t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X t dir packet) /\storage_index_origin s t /\ named_storage_index_span t dir buf /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_key_storage s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
assert(Ret:instance_ready t hp item).
{ destruct Ready60 as(Base & WidthI & Wide & Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item)_ Live (N.le_refl _) WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named (conj Base(conj WidthI(conj Wide Live))) b len Seg);unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp hp item H Named Ready60 ltac:(now rewrite Gl) Ret)|split]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60 (conj Ret Guard));[|now rewrite Gl].
refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g (strlit "bal_accounts"))Gl) _).
intros b len Part a C;apply Words.
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb (proj1(proj2(proj2(proj2 Regions)))) b len (or_intror Part))as Away.
unfold contained_word,segment_apart in *;lia.
- apply(named_storage_index_span_from_instance t dir buf hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold load_table;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & Tx & _).
rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz2a66.

Module Qz2a67.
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
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz1e6d Qz146e Qz13fb.
Import Qz266d Qz1a20 Qz1554 Qz13f7 Qz13fa Qz1480.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import alignment.
Import Qz18cb Qz19cc Qz1a21 Qz266e.
Import Qz19d2 Qz266f.
Import Qz848 Qz89e Qz1775 Qz2a62 Qzd79 Qzd78 Qzd77 Qz96.
Import Qz1a22 Qz2a64 Qz19f9 Qz19cd.
Import Qz1a26 Qz1a36 Qz197e.
Import Qz1a4c Qz1a39 Qz1a3e Qz1a3f Qz1a45 Qz1a4b Qz1a40 Qz769 Qz1e75 Qz2a65 Qz2a66.
Theorem initialized_account_index_indexed_scan input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_index_span u dir buf /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
set(Post:=fun a=>exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns Y) /\account_index_tables_covered a bs Y /\Reg a Y).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(named_storage_span_frame u v dir buf E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(After:forall a b,state_frame b=state_frame a ->Post a ->Post b).
{ intros a b E (Y & Ext & Cx & C & T);exists Y;exact(conj Ext(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns Y E(Cx Ce))(conj(account_index_covered_frame a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
apply(After(state_frame t)t(eq_sym(Id t))).
refine(builder_index_miss_post false en buf Pre Post _ Me _ _ t ret KB (Fr en _ (Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable)))) Run).
- intros a (T & Trk & I0 & _);exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Fr b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(account_index_key_indexed_scan a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(initialized_account_miss_indexed_scan input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide (fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N)) Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(Origin & SpanB & SepB & WB & Y & Ext & Step & Covered & Done).
exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered (conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))))).
Qed.
End Qz2a67.

Module Qz2a68.
Import Qz1a40.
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
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a11 Qz1a0f Qz19cd Qz19f9 Qz1666 Qz1665 Qz1661 Qz1509.
Import Qz1a12.
Import Qz1a39 Qz1a14 Qz1ef8 Qz1a42 Qz1a3e Qz1a3c Qz14fe Qz769 Qz13fc.
Theorem code_lookup_indexed_storage_extension {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X Y:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
named_storage_index_span s dir buf ->
w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n buf<=w2n(load_table(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,heap_ptr_at s hp ->heap_ptr_at t top ->storage_region_extension hp top X Y) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership Y t dir packet) /\ storage_index_origin s t /\ named_storage_index_span t dir buf /\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(code_lookup_storage_extension s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct(code_lookup_preserves_slab_storage_index s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp item rv M Sk Plain H Named Ready60
(Span hp item H Named Ready60) KeyFloor DirBuf BufTx RowFloor Run)as(top & Pt & Al & Grow & NamedT & Live & Words).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & FM & MF & FP & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qze0e.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx key q rv M H A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Accounts as(_ & Base & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
split;cycle 1.
{ split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(named_storage_index_span_from_instance t dir buf top item NamedT Live (Span hp item H Named Ready60))|].
unfold load_table;rewrite(Keep tx 72 (tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq & _)& _);destruct Dir as(_ & _ & LD & _);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k (or_intror(conj eq_refl eq_refl)) S).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Live Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Pt (proj1 Grow)(or_introl eq_refl) KeptName _).
intros p len Piece a Cell;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cover hp q H Row (proj2 Slot) c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qz2a68.

Module Qz2a69.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz1a4c Qz1a39 Qz1a3e Qz1a3f Qz1a45 Qz1a4b Qz1a40 Qz769 Qz1a4e Qz1a4d.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->forall b len,instance_segments st b len ->X b len.
Import Qz1a4f.

(* indexed_account_scan_tracking with an extra carried predicate: frame-stable, kept by the account
   vector writers, and kept by the remaining calls through Rest. *)
Theorem indexed_account_scan_tracking_carry {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->sourceBase<=w2n msg ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->Tables x ->index_message_separation x msg ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->
lexical_frame_calls account_scan_body x Inv2 (listed_builder_call account_scan_remaining_calls) ->
evaluate(account_scan_body,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Inc & T) & Su) & (Slot & Fields) & Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(indexed_account_scan_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(account_workspace_frame u v bs tx buf arr msg owns X E Mk)]|exact(index_separation_same_frame u v msg E Su)]|].
split;[split|];[change(gas_cell(state_frame v)tx 16=gas_cell x tx 16);now rewrite E|intros aw H off I;change(gas_cell(state_frame v)aw off=gas_cell x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(state_frame v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,state_frame v=state_frame u ->Inv2 u ->Inv2 v)by(intros u v E [I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:lexical_frame_calls account_scan_body x Inv2 account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(enter_observed_call account_scan_body x site caller f args body ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
unfold listed_builder_call in Vec;apply existsb_exists in Vec as(name & Ns & Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)account_vector_targets).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];cbn[account_vector_targets List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in *.
destruct(Frame (state_frame caller)u eq_refl Pre)as((Avail & Su) & Ret & Early).
destruct Avail as(X & Inc & Facts).
destruct(proj1 Facts)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(registered_scan_packet_view u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group & Cat).
pose proof(account_vector_keeps_indexed_storage_registration start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(account_vector_storage_index_span start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin & SpanT & Word).
pose proof(account_vector_retains_index_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:scan_index_separation last bs).
{ apply(scan_index_separation_from_coverage u last bs Origin);[|exact(block_pointer_from_runtime last bs tx msg fence first owns (proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n buf<=w2n(load_table(memory last)tx 40)) by (now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT (conj FloorT (named_storage_coverage_origin u last X X Origin(fun _ _ O=>O) CovIx)))))).
destruct(scan_vector_word_frame start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep & Slot & Fields).
enough(Old:Inv last).
{ split;[exact(Frame last (state_frame last) eq_refl Old)|exact(CF last (state_frame last) eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame (state_frame caller) u eq_refl Pre)Old(CF (state_frame caller) u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk & Buf & Prefix & Index & LC);split;[exact(account_vector_retains_read_mark start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(account_vector_retains_index_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(account_vector_retains_lookup_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(scan_vector_index_separation start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret)) off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L & U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:lexical_frame_calls account_scan_body x Inv2 (fun f=>listed_builder_call scan_readers f ||account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(scan_calls_from_writers account_scan_body x Inv2 [] C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2 (state_frame z)z eq_refl).
apply(checked_lexical_frame_control account_scan_body x Inv2 C (fun _=>false) _ Calls ltac:(intros p Bad;discriminate Bad) _ checked_account_scan_writers _ _ _ (lr0 _ _) Run Logic.I).
apply(Frame2 x (state_frame x) eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.
End Qz2a69.

Module Qz2a6a.
Import Qz769 Qz1a40.
Import Qz197e Qz2a5a.
Import Qz2a5b.
Import Qz1a22.
Import Qz848.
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
Import Qz19ca Qz2a55 Qz1a0d Qzd81 Qzd80 Qz12c Qzd77 Qzd7d Qzb Qz7b0 Qz1480 Qz10bb Qz7b1 Qz15af Qz14a5 Qz1dd Qz1029 Qz7f8 Qz12f2 Qzc4 Qz96 Qz1529 Qz19c9 Qzdff Qz18c1 Qz1d0.
Import alignment.
Import Qz2a56 Qz19d2 Qz18cb Qz19cc Qz266c Qz1521 Qz151d Qz151b Qz13fb Qz13fa Qz9f8 Qz45e Qz7ca Qza14 Qzc81.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz2a57 Qz2a58.
Import Qz1a28 Qz1a14 Qz19cd Qz19f9.
Import Qz1562 Qz80b Qzd81 Qza12 Qz819 Qz1a0 Qze0e.
Import Qz1a19 Qz1a15 Qz2a5c Qz2a63.
Import Qz1a4f Qz2a67 Qz2a68 Qz1a3e Qz1a4b Qz1a4c Qz1a39.
Import Qz2a69.

(* initialized_indexed_account_scan_iteration carrying an extra predicate across the vector writers,
   idx_start_account and get_code. *)
Theorem initialized_indexed_account_scan_iteration_carry input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz15.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->Tables x ->
FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation x msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock z ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(state_frame caller) ->Inv(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(state_frame caller) ->Inv(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry x ->evaluate(account_scan_body,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0 & Inc0 & Initial & Mark0);pose proof(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(path_code _ _ (proj1 M) _ _ Sx)as C.
refine(indexed_account_scan_tracking_carry start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base (reached_trans _ _ _ _ _ _ Root Sys) Build Scan Range Msg (runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init)) Capture (ex_intro _ X0(conj Inc0(conj Initial Mark0))) Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev [Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||listed_builder_call [strlit "get_code"] f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(enter_observed_call account_scan_body x site caller _ args cmd ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
lookup_merge_table_body Look (function_body guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(account_index_entry_frame start x u (proj1 M) Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)builder_key=Some(ValWord buf))by(change(FLOOKUP(globals(state_frame u))builder_key=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame u))nibble_key=Some(ValWord nib));now rewrite Fr).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(initialized_account_index_observations input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))
as((Tf & Sf) & Obs).
destruct(indexed_account_scan_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input & Span & Apart & ReadFloor & CovIx).
destruct(account_workspace_frame x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX & Xb & Xp & IndexCov & LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(initialized_account_index_indexed_scan input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init)) Xb Xp Wide IndexCov (conj Input(conj Span(conj Apart (conj eq_refl(storage_index_origin_frame u u eq_refl))))) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))as(Y & Ext & LookupAfter & NewIndexes & Got & NewSpan & NewSep & Eq40 & EndOrigin).
assert(FloorT:w2n buf<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:protected_account_read_mark u bs tx Y)by(destruct MkX as(Key0 & Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _ (Cover h r H R S b0 len Piece))]).
destruct(initialized_account_index_peer input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (Build_record_table 40 52 56 8) ltac:(cbn;tauto) D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))as(_ & Peer).
pose proof(protected_read_mark_observation u fin bs tx msg fence first owns Y (proj1(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)) Peer PrevMk)as Mk.
enough(Old:Inv(state_frame fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia) Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(account_workspace_frame fin (state_frame fin) bs tx buf arr msg owns Y eq_refl (conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(indexed_account_scan_frame fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl (conj Got(conj NewSpan(conj NewSep (conj FloorT (named_storage_coverage_origin u fin X0 Y EndOrigin Ext CovIx))))))|exact(index_separation_same_frame fin (state_frame fin) msg eq_refl Sf)]|].
pose proof(scan_observations_trans x u fin tx (index_scan_word owns lo bs arr buf) (scan_observations_same_frame x u tx _ Fr) Obs)as(Dsc & W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold listed_builder_call in Code;apply existsb_exists in Code as(nm & [<-|[]] & E);apply bool_decide_spec in E;subst f.
pose proof(enter_observed_call account_scan_body x site caller _ args cmd ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
lookup_merge_table_body Look (function_body guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X & Inc & T & Mk) & Sc) & (Slot & Fields) & Early).
destruct(indexed_account_scan_frame (state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(account_workspace_frame (state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover & Xb & Xp & Cov & LC).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(get_code_preserves_protected_read_mark u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_ & Mf).
destruct(code_lookup_indexed_storage_extension u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord Low (proj1 Cover)(proj2 Cover) Strong Span KeyDir DirBuf ltac:(lia) ReadFloor Ev (fun hp top H T=>read_mark_regions_extend u fin hp top X H T))as(Done & Origin & NewSpan & Eq40).
assert(FloorT:w2n buf<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:scan_index_separation fin bs).
{ apply(scan_index_separation_from_coverage u fin bs Origin);[|exact(block_pointer_from_runtime fin bs tx msg fence first owns (proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(account_code_retains_index_coverage u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(account_code_retains_index_coverage u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:account_index_tables_covered fin bs (read_mark_regions u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(code_lookup_workspace_coverage u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord (proj1 Tu) LC (fun p len O=>or_introl O) Mf Ev)as FinalCov.
pose proof(code_lookup_index_separation u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu (index_separation_same_frame (state_frame caller)u msg eq_refl Sc) Ev)as Sf.
destruct(initialized_code_lookup_scan_fields input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv D Root To Ord Low PL BO BOend Tu Ev)as((Slot' & Fields') & W).
enough(Old:Inv(state_frame fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(read_mark_regions u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(indexed_account_scan_frame fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Done(conj NewSpan(conj NewSep (conj FloorT (named_storage_coverage_origin u fin X (read_mark_regions u fin X) Origin (fun _ _ A=>or_introl A) CovIx))))))|exact(account_workspace_frame fin (state_frame fin) bs tx buf arr msg owns _ eq_refl (conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(index_separation_same_frame fin (state_frame fin) msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;exact(eq_trans(W a(Selected a A))(Early a A)).
Qed.
End Qz2a6a.

Module Qz2a6b.
Import Qz1a28.
Import Qz1a22.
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
Import Qz19ca Qz2a55 Qz1a0d Qzd81 Qzd80 Qz12c Qzd77 Qzd7d Qzb Qz7b0 Qz1480 Qz10bb Qz7b1 Qz15af Qz14a5 Qz1dd Qz1029 Qz7f8 Qz12f2 Qzc4 Qz96 Qz1529 Qz19c9 Qzdff Qz18c1 Qz1d0.
Import alignment.
Import Qz2a56 Qz19d2 Qz18cb Qz19cc Qz266c Qz1521 Qz151d Qz151b Qz13fb Qz13fa Qz9f8 Qz45e Qz7ca Qza14 Qzc81.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz2a57 Qz2a58.
Import panLang.
Import Qz2a59 Qz151f Qz171 Qzbf Qz257 Qz18e9 Qz19d2 Qz18c1 Qza12 Qzc42 Qz848 Qz9aa Qz9a8 Qzd7b Qz847 Qz89e Qzc45 Qz8e.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import Qz19cd Qz19f9.
Import Qz1562 Qz80b Qzd81 Qza12 Qz819 Qz1a0 Qze0e.
Import Qz1a19.
Import Qz1a4f.
Import Qz2a6a.

(* indexed_account_scan_loop carrying an extra predicate through every iteration. *)
Theorem indexed_account_scan_loop_carry input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let Inv2:=fun u=>Inv u /\Carry u in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz15.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b scan_loop first_head ->state_frame first_head=state_frame b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock z ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry b ->evaluate(scan_loop,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0 & Inc0 & Strong & Mark0);pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Strong))as Init.
destruct(proj1 Init)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Row & _).
destruct(row_binding_member b tx tx_rows fs (Build_record_table 16 20 24 32) Row (or_intror(or_introl eq_refl)))
as(pre & item & post & _ & (Cell & _)).
assert(Frame:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Inc & Tu & Mk) & Su) & Dsc & W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(account_workspace_frame u v bs tx buf arr msg owns X E Mk)];exact(indexed_account_scan_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(index_separation_same_frame u v msg E Su)]|].
exact(scan_observations_trans b u v tx wanted(conj Dsc W)(scan_observations_same_frame u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Frame2:forall u v,state_frame v=state_frame u ->Inv2 u ->Inv2 v)by(intros u v E [I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(state_frame first_head)).
{ apply(Frame b _ (eq_trans(Id first_head)Entry));exact(conj(conj (ex_intro _ X0(conj Inc0(conj Strong Mark0))) Stable)(scan_observations_same_frame b b tx wanted eq_refl)). }
assert(Start2:Inv2(state_frame first_head))by(exact(conj Start(CF b _ (eq_trans(Id first_head)Entry) Cb0))).
assert(Step:normal_frame scan_loop first_head Inv2 account_scan_body).
{ intros x u r It Ev Normal [Prior CPrior].
pose proof(CF _ x (eq_sym(Id x)) CPrior)as CPx.
pose proof(falls_through_sound account_scan_body account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x (eq_sym(Id x)) Prior)as((Tx & Sx) & Dsc & W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(captured_account_write_table b x tx (table_address item) Cb Ts Cell At)as Saved.
assert(Capture:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ intros aw Arg;unfold has_word in Saved,Arg;rewrite Saved in Arg;injection Arg as <-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)builder_key=Some(ValWord buf)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(output_descendant_nibble_origin input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(reached_return_time _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(initialized_indexed_account_scan_iteration_carry input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia) CF (LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx) CPx Ev)as((End & Du & Wu) & Cu).
apply(Frame2 u _ (Id u));exact(conj(conj End(scan_observations_trans b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z (eq_sym(Id z))).
exact(normal_frame_loop scan_loop first_head Inv2 outer_guard account_scan_body Step first_head z None (reached_root _ _) Run Logic.I Start2).
Qed.
End Qz2a6b.

Module Qz2a6c.
Import Qz1a28.
Import Qz1a22.
Import Qz1a19 Qz1a18 Qz1a16.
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
Import Qz19ca Qz2a55 Qz1a0d Qzd81 Qzd80 Qz12c Qzd77 Qzd7d Qzb Qz7b0 Qz1480 Qz10bb Qz7b1 Qz15af Qz14a5 Qz1dd Qz1029 Qz7f8 Qz12f2 Qzc4 Qz96 Qz1529 Qz19c9 Qzdff Qz18c1 Qz1d0.
Import alignment.
Import Qz2a56 Qz19d2 Qz18cb Qz19cc Qz266c Qz1521 Qz151d Qz151b Qz13fb Qz13fa Qz9f8 Qz45e Qz7ca Qza14 Qzc81.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz2a57 Qz2a58.
Import panLang.
Import Qz2a59 Qz151f Qz171 Qzbf Qz257 Qz18e9 Qz19d2 Qz18c1 Qzc42 Qz848 Qz9aa Qz9a8 Qzd7b Qz847 Qz89e Qzc45 Qz8e.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import Qz1514 Qz144c.
Import Qz19f9 Qz19cd Qz1562 Qz80b Qzd81 Qza12 Qz819 Qz1a0 Qze0e.
Import Qz1a4f.
Import Qz2a6b.

(* builder_indexed_account_storage_handoff carrying an extra predicate to the storage-tail entry. *)
Theorem builder_indexed_account_storage_handoff_carry input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz15.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock final ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry b ->
evaluate(builder_incorporation_call,b)=(None,final) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\(Inv mid /\Carry mid) /\
(withdrawal_empty_outer mid ->state_frame final=state_frame mid) /\exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build)))as C.
destruct(builder_account_and_storage_stages b final C Run)as(first_head & mid & Visit & Entry & Loop & Tail & Empty & Last).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(indexed_account_scan_loop_carry input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia) CF LV LI LC Cb0 Loop).
Qed.
End Qz2a6c.

Module Qz2a6d.
Import ProtectedGlobal.
Import Qzd74.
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
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz1e6d Qz146e Qz13fb.
Import Qz266d Qz1a20 Qz1554 Qz13f7 Qz13fa Qz1480.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import alignment.
Import Qz18cb Qz19cc Qz1a21 Qz266e.
Import Qz19d2 Qz266f.
Import Qz848 Qz89e Qz1775 Qz2a62 Qzd79 Qzd78 Qzd77 Qz96.
Import Qz1a22 Qz2a64 Qz19f9 Qz19cd.
Import Qz1a26 Qz1a36 Qz197e.
Import Qz1a4c Qz1a39 Qz1a3e Qz1a3f Qz1a45 Qz1a4b Qz1a40 Qz769 Qz1e75 Qz2a65 Qz2a66.
Import Qz1e76 Qz166b Qzd8d Qza0c.

(* Memory kept by idx_start_account on any region set apart from the key buffer, the bs+72 row and
   the account index (their entry instances). *)
Theorem account_index_keeps input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix (K:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_index_span u dir buf /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->(forall h b len,heap_ptr_at en h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->segment_apart b len buf 64) ->
(forall h r,heap_ptr_at en h ->reusable_instance_ready en h r ->gas_cell en bs 72=Word(table_address r) ->apart_from K r) ->
(forall h r,heap_ptr_at en h ->instance_ready en h r ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->owns_kept K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en /\be a=be en /\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(named_storage_span_frame u v dir buf E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(SameFr:forall a b,state_frame b=state_frame a ->Same a ->Same b).
{ intros a b E (G & Dm & Bm & Mm);split;[intro gk;change(FLOOKUP(globals(state_frame b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(state_frame b)=memaddrs en);rewrite E;exact Dm|split;[change(be(state_frame b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(state_frame b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
(* entry facts: the bs+72 row and the account index sit apart from the key buffer *)
pose proof Initial as(Ren & SpanEn & SepEn & _ & _).
pose proof(proj1 Ren)as(hen & os & fs & ws & Hen & _ & Mx & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & _).
destruct(row_binding_member en bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,instance_segments q c w ->segment_apart c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold segment_apart in *;lia. }
destruct(proj2 Ren)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & _ & ReadyAI & _ & BufAI & _).
assert(hc=hen)by(unfold heap_ptr_at in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a ->
(forall h b len,heap_ptr_at a h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) /\
(forall h r,heap_ptr_at a h ->reusable_instance_ready a h r ->gas_cell a bs 72=Word(table_address r) ->apart_from K r) /\
(forall h r,heap_ptr_at a h ->instance_ready a h r ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r)).
{ intros a (Ga & Da & Ba & Ma).
assert(HA:forall h,heap_ptr_at a h ->h=hen)by(intros h H;unfold heap_ptr_at in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq & Wq & Wideq & Cq).
assert(Rqa:reusable_instance_ready a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(reusable_contents_frame en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:gas_cell a bs 72=gas_cell en bs 72).
{ unfold gas_cell;apply Ma;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(reusable_address_unique a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(gas_cell en bs 72=Word(table_address q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La & Wa & Widea & Ca).
assert(Raa:instance_ready a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(table_contents_frame en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold segment_apart in A;destruct C;lia. }
assert(r=ai).
{ apply(reusable_address_unique a hen hen r ai(fresh_instance_is_reusable a hen r R)(fresh_instance_is_reusable a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }

cut(owns_kept K en(state_frame t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(builder_index_miss_post false en buf(fun a=>Pre a /\Same a)(fun a=>owns_kept K en a)_ Me _ _ t ret KB
(conj(Fr en _ (Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _ (Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a (_ & (_ & _ & _ & Ma)) b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold segment_apart in A;destruct C;lia.
- intros p a b Piece Reach Key Ev (Ta & Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev)as(Loc & Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _ (Id b));destruct(SameFr (state_frame a)a (eq_sym(Id a))Sa0)as(Ga & Da & Ba & Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db & _ & Bb & _).
split;[intro gk;rewrite <-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _ (routine_keeps_global_sound gk 5) p _ a b _ (proj1 Ma) Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(account_index_key_indexed_scan a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key (Ta & Sa0) Ev.
pose proof(SameFr (state_frame a)a (eq_sym(Id a))Sa0)as Sa.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa1).
pose proof(Moved a Sa)as(MB & M72 & MAI).
pose proof(account_miss_keeps input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide (fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N)) Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold segment_apart in A;destruct C;lia.
Qed.
End Qz2a6d.

Module Qz2a6e.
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
Import Qz1a40.
Import Qz1a4b.
Import Qz1a39.
Import Qz18cb.
Import Qz7ca.
Import Qz45e.
Import Qz9f8.
Import Qz13fa.
Import Qz1a15.
Import Qz1580.
Import Qz26.
Import Qza01.
Import Qz2be.
Import Qzd7d.
Import Qz166b.
Import Qz769.
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qza0c Qz1a3e Qz1a3c.
Example vector_storage_index_closed:forallb(Qz257.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1a4f Qz2a34 Qz1a57 Qz1a4e Qz19cd Qzf20 Qz176e Qz1564 Qzd7b.

(* In a registered scan state the table at bs+72 is fresh-ready (a block row of the packet catalog). *)
Lemma registered_fresh72 {F}(v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
registered_scan_with v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
forall h r,heap_ptr_at v h ->reusable_instance_ready v h r ->table_address r=load_table(memory v)bs 72 ->instance_ready v h r.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & _) h r H R E.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(row_binding_member v bs _ old account_index_table B ltac:(apply List.in_or_app;right;now left))as(pre & q & post & Eq & ((_ & Gq) & _)).
assert(Iq:List.In q old)by(rewrite Eq;apply List.in_elt).
assert(O:record_offset account_index_table=72)by(vm_compute;reflexivity).
rewrite O in Gq.
pose proof(Strong q(List.in_or_app _ _ _(or_introl Iq))(or_introl Iq))as Rq.
assert(r=q).
{ apply(reusable_address_unique v hp hp r q R(fresh_instance_is_reusable v hp q Rq)).
rewrite E;change(theWord(gas_cell v bs 72)=table_address q);rewrite Gq;reflexivity. }
subst r;exact Rq.
Qed.

(* S1-S3 across an account vector writer in the account scan. *)



Import SourceSemantics.
Import Qz2a68 Qz1a0e Qze0e Qze13 Qz1a19 Qz1a28 Qzdff.

(* S1-S3 across a get_code call in the account scan: everything but the tx+40 code table and the
   sk_buf key is kept below the heap. *)



Import Qz1a22 Qz2a67 Qz2a6d Qzc8c Qz306 Qz30a Qz248 Qz5d8 Qz633 Qzd74 Qz1457.

(* S1-S3 across idx_start_account in the account scan. *)
End Qz2a6e.

Module Qz2a6f.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz145b Qzd81 Qz3c6 Qzf0f Qz2689 Qz1a25 Qz1a0 Qz13fc Qz145a Qz1a23 Qz18cd Qz12c Qz9b Qz1bd Qza12 Qz819.
Open Scope N_scope.

Lemma stable_headers_keep_storage_peers {F}(s t:state 64 F)bs bo buf X hp r ix:
builder_storage_peer_facts s bs bo buf X ->heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
gas_cell t bs 72=gas_cell s bs 72 ->FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,contained_word(table_address r)88 a ->memory t a=memory s a) ->
(forall a,contained_word(table_address ix)88 a ->memory t a=memory s a) ->
(forall h,heap_ptr_at t h ->forall b len,X b len ->w2n b+len<=w2n h) ->
builder_storage_peer_facts t bs bo buf X.
Proof.
intros Geometry H Ret Name W R Field Index Hr Hi Bound.
destruct(Geometry hp r ix H Ret Name W R)as(Old & Buf & AR & AI).
pose proof Ret as(_ & Slot & _ & _ & _ & Rr & _).
intros top q ni Pt Read N _ Rt.
destruct Read as(_ & TSlot & _ & _ & _ & Rq & _).
assert(A:table_address q=table_address r).
{ pose proof(proj2 TSlot)as T;rewrite Field,(proj2 Slot)in T;now injection T. }
assert(B:table_address ni=table_address ix)by(rewrite Index,Name in N;now injection N).
pose proof(unchanged_row_header_identity s t hp top r q Rr Rq A Hr)as ->.
pose proof(unchanged_row_header_identity s t hp top ix ni(fresh_instance_is_reusable s hp ix R)(fresh_instance_is_reusable t top ni Rt)B Hi)as ->.
split;[|exact(conj Buf(conj AR AI))].
intros b len Part;specialize(Old b len Part);specialize(Bound top Pt b len Part);lia.
Qed.


Import Qza0 Qz146c Qz166e Qzf Qzd Qz1d0.

Lemma builder_storage_peer_frame {F}(s t:state 64 F)bs bo buf X:
state_frame t=state_frame s ->builder_storage_peer_facts s bs bo buf X ->
builder_storage_peer_facts t bs bo buf X.
Proof.
intros Frame Facts hp r ix Heap Read Name Width Ready.
apply(Facts hp r ix).
- change(heap_ptr_at(state_frame s)hp);rewrite <-Frame;exact Heap.
- exact(retained_read_row_frame t s hp bo bo bs r (eq_sym Frame) Read).
- change(FLOOKUP(globals(state_frame s))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite <-Frame;exact Name.
- exact Width.
- exact(ready_frame t s hp ix (eq_sym Frame) Ready).
Qed.
End Qz2a6f.

Module Qz2a70.
Import Qz176f Qz1210.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz197f Qz1a25 Qz1a23 Qzc4.
Import Qz1a4f Qz1a40 Qz1a4b Qz1a4c Qz1a55 Qz1a3f Qz769 Qz166b.
Import Qz1a56 Qz268c Qz2a6f Qz2689 Qz145b Qz1a3e Qz19f9 Qz1661.
Theorem indexed_storage_peers_after_writer {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X (Extra:word 64->N->Prop):
let Reg:=fun u=>registered_scan_with u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(indexed_storage_scan_ownership X u dir packet) in
Reg s ->Reg t ->account_scan_workspace s bs tx buf arr msg owns X ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
named_storage_index_covered s X ->(forall b len,Extra b len ->X b len) ->
builder_storage_peer_facts s bs bo buf Extra ->owns_kept X s t ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
builder_storage_peer_facts t bs bo buf Extra.
Proof.
intros Reg Rs Rt Work Order Floor L Before Fit Named Cover Peers Kept Name.
destruct(indexed_storage_workspace_layout s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X Rs Work Order Floor L Before Fit)
as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Ni & Size & (Ri & _) & H & _ & _ & _ & _ & _ & Bind & Ready & _ & _ & _ & _ & _ & Ret & _).
pose proof Work as(_ & _ & _ & Index & Lookup).
pose proof(proj1 Rs)as(h & os & fs & ws & Hh & _ & _ & _ & Tx & _ & _ & _ & _ & _ & B & T & W & Group & _).
specialize(Lookup h os fs ws Hh B T W Group).
apply(stable_headers_keep_storage_peers s t bs bo buf Extra hp r ix Peers H Ret Ni Size Ri);[|exact Name| | |].
- unfold gas_cell;destruct(Lookup (bs+n2w 72)%w ltac:(left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia))as(b & len & O & C);exact(Kept b len _ O C).
- intros a C;apply(Kept (table_address r)88 a);[exact(Index hp r H Ready(or_introl(proj2 Bind))_ _ (or_introl(conj eq_refl eq_refl)))|exact C].
- intros a C;apply(Kept (table_address ix)88 a);[exact(Named hp ix H Ni Ri _ _ (or_introl(conj eq_refl eq_refl)))|exact C].
- intros ht Pt b len Part.
destruct Rt as(_ & h0 & pts & recs & zs & old & fresh & idx & P & Dir0 & B0 & T0 & G0 & Strong0 & Sep0 & Name0 & Width0 & Start0 & Ready0 & IXapart & Scratch & SI & Floor0 & Limit & Regions & (Heat & (origin0 & registry0 & reg0 & ((St & XS & Frozen) & _) & _) & index0 & _) & IX).
unfold heap_ptr_at in Pt,P;rewrite P in Pt;injection Pt as <-.
exact(proj1(proj2(proj2(XS b len(Cover b len Part))))).
Qed.
End Qz2a70.

Module Qz2a71.
Import Qz176f Qz1210.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz197f Qz1a25 Qz1a23 Qzc4.
Theorem storage_workspace_word_frame {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len a,X b len ->contained_word b len a ->memory t a=memory s a) ->
account_scan_workspace t bs tx buf arr msg owns X.
Proof.
intros (Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest) ((Key & Mark) & Buf & Prefix & Index & Cover) Dom Byte NameEq Keep.
assert(Frame:forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros os fs ws Bl Tr Warm Gr a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p & k & A & S);exact(Keep p k a A S). }
pose proof(lookup_coverage_return s t bs tx msg fence first hp hp owns X Runtime H(N.le_refl _)Dom Byte Cover Frame)as Cf.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
pose proof(Frame os fs ws Bl Tr Warm Gr)as Words.
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
set(spec:=Build_record_table 40 52 56 8);assert(Mem:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Mem)as(xs & r & ys & Eq & Slot & W & Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj2 Slot)as Field;change(gas_cell s tx 40=Word(table_address r))in Field.
assert(F40:gas_cell t tx 40=gas_cell s tx 40).
{ unfold gas_cell;apply Words;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(Mk:protected_account_read_mark t bs tx X).
{ split;[exact Key|];intros top q Pt Q SlotT;assert(E:table_address q=table_address r)by congruence.
assert(Same:q=r)by(apply(unchanged_row_header_identity s t hp top r q R Q E);intros a C;exact(Keep _ _ a(Mark hp r H R Field _ _ (or_introl(conj eq_refl eq_refl)))C)).
subst q;exact(Mark hp r H R Field). }
refine(conj Mk(conj Buf(conj Prefix(conj _ Cf)))).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs0 & row & ys0 & Er & Bound & _).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:instance_ready s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
eapply(account_index_covered_words s t hp bs row ix X);[exact H|exact Rdy|exact Ready|exact(proj2 Bound)|exact Name| |exact NameEq| | |exact Index].
- unfold gas_cell;apply Words;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _ (or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _ (or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qz2a71.

Module Qz2a72.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Import Qz1603 Qz1661 Qz160e Qz758 Qz19f Qz592 Qzd93 Qze00 Qz80b Qz1446 Qz13f3.
Lemma storage_remove_list_footprint {F}(s:state 64 F)hp R out l(frame:heap_assertion):
storage_regions_inv s hp R out ->R l 24 ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
removal_list_layout s frame.
Proof.
intros(Below & Data & Disj & Formed & Ro & H & Al & Limit) Rl L W Apart.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as((L0 & L8 & L16) & UsedLe & Slots & _ & Before & SepL & (_ & DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & L2 & L3);destruct(Below data(slots*40)Rd)as(D1 & D2 & D3).
pose proof(w2n_lt hp)as Top.
exists l,data,used,40;split;[exact L|split;[exact W|split;[exact L0|split;[exact L8|]]]].
split;[lia|split;[change(72<18446744073709551616);lia|split;[nia|]]].
intros a Cell;pose proof(Apart a Cell l 24 Rl)as Header;pose proof(Apart a Cell data(slots*40)Rd)as Array.
split;[intros ->;rewrite frame_slot_offset in Header by lia;lia|nia].
Qed.
End Qz2a72.

Module Qz2a73.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Import Qz13ef Qz171 Qzbf Qz22 Qz13f0.
Import Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz10c4 Qz1430 Qz10c5 Qz14e4.
Import Qz15fe Qz1602.
Import Qz1603 Qz1604 Qz13f3 Qz1601.
Import alignment.
Import Qza12 Qze32 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03 Qze6a Qza0f Qza0c Qze24 Qz198 Qz537.

Import Qz10c4 Qz13f3 Qz142f.
Import Qz1000 Qz1430 Qz10c5 Qz1002 Qz195 Qz197 Qz13f6 Qz14df Qz14c3 Qz847.
Import Qz818 Qz81e Qz81b Qz5bd Qz834 Qz82c Qz83c Qz1c0 Qz5be.
Import Qz5b4 Qz1b6 Qz1bd Qz1434 Qz1dd Qz7b0 Qz15.
Import Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz15ff.

Import Qz1607.

Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qza0 Qz9c Qz9d Qz99.
Import Qzb0 Qz2c1 Qz112 Qzfc9 Qz1d0 Qz3c6 Qz819 Qz80b Qz82b Qz825 Qz827 Qz19f.
Import Qz829 Qz838 Qz81f Qz89a Qz15fe Qz1600 Qz1601 Qz1602 Qz160c.
Import SourceSemantics.
Import extra.
Import Qz1607 Qz171 Qz827 Qzfc9 Qz2c1 Qz89a Qz825 Qz82b.

Import Qz81b.
Import Qz160d.
Import Qzf12 Qz7f5 Qz382 Qz432 Qze35 Qzf26.



Import Qz1610.

Import Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4.
Import Qz136 Qz1b8 Qzfe Qz19c Qzd6 Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be.
Import Qz1bf Qz511 Qz512 Qz11 Qz1f Qz513 Qz53f Qz53d Qz531 Qz540 Qz546.
Import Qz54c Qz545 Qz559 Qz55a Qz53e Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515.
Import Qz538 Qz53c Qz541 Qz52e Qz55c Qz55d Qz55e Qz55f Qz560 Qz56f.
Import Qz564 Qz566 Qz570 Qz568 Qz569 Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c.
Import Qz592 Qz587 Qz582 Qze37 Qze38 Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af.
Import Qze44 Qze36 Qze45 Qze1c Qze47 Qz5b2 Qze48 Qz523 Qz524 Qz562.
Import Qze46 Qze49 Qze1b Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac.
Import Qz1a1 Qz51d Qz51c Qz1ab Qz51e Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13.
Import Qzd81 Qze19 Qze02 Qzd80 Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a.
Import Qzdbe Qze3b Qze42 Qze43 Qze4a Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qze4e Qze29 Qze4f Qz80c Qz817 Qz160f Qz15fb Qz59a Qz1b0 Qz1c3.
Import Qz5a0 Qz5a1 Qz534 Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c.
Import Qze1f Qze2d Qze2e Qze2f Qze2a Qze33 Qze52 Qzdff Qz15f5 Qz15f6.
Import Qz165f Qz81f Qz848.

Import Qza1 Qza2 Qz8e Qz2e9 Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad.
Import Qz7da Qz7d9 Qz7b1 Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz5da Qz5bf Qz7f4 Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd.
Import Qz802 Qz803 Qz81c Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820.
Import Qz846.
Import Qz1660 Qz160e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1661 Qz2a72 Qze00 Qz3c6.
Theorem storage_lookup_remove_old_word {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx ret a:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
(forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->~instance_cell r a ->
evaluate(remove_lookup,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I Avoid Apart Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returning_sequence remove_call _ _ _ _ eq_refl Tail)as(u2 & Cl & Rest).
destruct(call_none _ _ _ _ Cl)as(b2 & ls2 & rt2 & v2 & z2 & Entry & Body & ->).
pose proof Entry as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in * end.
assert(Ie2:xgroup_inv X s0 en2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
pose proof(xgroup_inv_list_remove X s0 en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
assert(Kept:memory z2 a=memory s a).
{ pose proof(storage_remove_list_footprint en2 heap R out x(word_points_to a(memory s a))(proj2 Ie2)Rx eq_refl eq_refl
(fun p Eq=>ltac:(change(p=a)in Eq;subst p;exact Avoid)))as(l0 & data & n & width & Ll & Ww & L0 & L8 & Pos & Small & Fit & Ex).
destruct(Ex a eq_refl)as(Hd & Ar).
pose proof(builder_remove_list_frame en2 z2 l0 data n width v2(proj1 M1)Ll Ww L0 L8 Pos Small Fit Body a Hd Ar)as E.
exact(eq_trans E(f_equal(fun z=>memory z a)F1)). }
destruct(evaluate_invariants _ _ _ _ Body)as(_ & _ & _ & _ & _ & _ & C2 & _).
set(w2:=set_locals(locals s1)z2)in *.
assert(Iw:xgroup_inv X s0 w2 heap rows R out)by(apply(xinv_frame X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=guest_table)by(change(code z2=guest_table);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
assert(W2Kept:memory w2 a=memory s a)by exact Kept. clearbody w2.
destruct(returning_sequence remove_drop _ _ _ _ eq_refl Rest)as(u3 & Dr & Rt).
rewrite(return_state _ _ _ _ Rt);change(memory u3 a=memory s a).
unfold remove_drop in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3 & ls3 & rt3 & v3 & z3 & Entry3 & Body3 & ->).
pose proof Entry3 as(vs3 & Args3 & Look3 & _).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as <-.
destruct del_decl as(ps & Dd & ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in * end.
assert(Ie3:xgroup_inv X s0 en3 heap rows R out)by(apply(xinv_frame X s0 w2);[reflexivity|exact Iw]).
pose proof Ie3 as(((Gr & _) & _) & _);destruct(Gr rec0 r H0)as(_ & _ & (_ & Ready & _) & _).
exact(eq_trans(runtime_delete_writes en3 z3 r heap v3(proj1 Ready)Cw eq_refl Body3 a Apart)W2Kept).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as <-;exact W2Kept.
Qed.
End Qz2a73.

Module Qz2a74.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Import Qz13ef Qz171 Qzbf Qz22 Qz13f0.
Import Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz10c4 Qz1430 Qz10c5 Qz14e4.
Import Qz15fe Qz1602.
Import Qz1603 Qz1604 Qz13f3 Qz1601.
Import alignment.
Import Qza12 Qze32 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03 Qze6a Qza0f Qza0c Qze24 Qz198 Qz537.

Import Qz10c4 Qz13f3 Qz142f.
Import Qz1000 Qz1430 Qz10c5 Qz1002 Qz195 Qz197 Qz13f6 Qz14df Qz14c3 Qz847.
Import Qz818 Qz81e Qz81b Qz5bd Qz834 Qz82c Qz83c Qz1c0 Qz5be.
Import Qz5b4 Qz1b6 Qz1bd Qz1434 Qz1dd Qz7b0 Qz15.
Import Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz15ff.

Import Qz1607.

Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qza0 Qz9c Qz9d Qz99.
Import Qzb0 Qz2c1 Qz112 Qzfc9 Qz1d0 Qz3c6 Qz819 Qz80b Qz82b Qz825 Qz827 Qz19f.
Import Qz829 Qz838 Qz81f Qz89a Qz15fe Qz1600 Qz1601 Qz1602 Qz160c.
Import SourceSemantics.
Import extra.
Import Qz1607 Qz171 Qz827 Qzfc9 Qz2c1 Qz89a Qz825 Qz82b.

Import Qz81b.
Import Qz160d.
Import Qzf12 Qz7f5 Qz382 Qz432 Qze35 Qzf26.



Import Qz1610.

Import Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4.
Import Qz136 Qz1b8 Qzfe Qz19c Qzd6 Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be.
Import Qz1bf Qz511 Qz512 Qz11 Qz1f Qz513 Qz53f Qz53d Qz531 Qz540 Qz546.
Import Qz54c Qz545 Qz559 Qz55a Qz53e Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515.
Import Qz538 Qz53c Qz541 Qz52e Qz55c Qz55d Qz55e Qz55f Qz560 Qz56f.
Import Qz564 Qz566 Qz570 Qz568 Qz569 Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c.
Import Qz592 Qz587 Qz582 Qze37 Qze38 Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af.
Import Qze44 Qze36 Qze45 Qze1c Qze47 Qz5b2 Qze48 Qz523 Qz524 Qz562.
Import Qze46 Qze49 Qze1b Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac.
Import Qz1a1 Qz51d Qz51c Qz1ab Qz51e Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13.
Import Qzd81 Qze19 Qze02 Qzd80 Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a.
Import Qzdbe Qze3b Qze42 Qze43 Qze4a Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qze4e Qze29 Qze4f Qz80c Qz817 Qz160f Qz15fb Qz59a Qz1b0 Qz1c3.
Import Qz5a0 Qz5a1 Qz534 Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c.
Import Qze1f Qze2d Qze2e Qze2f Qze2a Qze33 Qze52 Qzdff Qz15f5 Qz15f6.
Import Qz165f Qz81f Qz848.

Import Qza1 Qza2 Qz8e Qz2e9 Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad.
Import Qz7da Qz7d9 Qz7b1 Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz5da Qz5bf Qz7f4 Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd.
Import Qz802 Qz803 Qz81c Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820.
Import Qz846.
Import Qz1660 Qz160e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1661 Qz2a73 Qze00.
Theorem storage_remove_old_word {F} X(s0 s z:state 64 F) rows heap R out acc addr key idx ret a:
xgroup_inv X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->
outer_values s acc(fun rec=>exists r,rows rec r) ->
has_word s(strlit "addr")addr ->has_word s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
(forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->(forall rec r,rows rec r ->~instance_cell r a) ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros Inv M Acc Outer A K I Avoid Apart Run.
rewrite remove_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")addr)by reflexivity.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
change(memory last a=memory s a).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(outer_hit_owned en z1 acc addr rec _ Cen Te Ke Outer Get)as(r & Hr).
pose proof I1 as(((Rows & _) & _) & _);destruct(Rows rec r Hr)as(Gr & Mr & _).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s2:=set_var(strlit "t")(ValWord(table_address r))s1)in *.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
assert(T2:has_word s2(strlit "t")(table_address r))by(unfold has_word,s2;apply local_at_set).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word,s2;rewrite local_after_set,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite local_after_set,Os1 by discriminate;exact I).
exact(eq_trans(storage_lookup_remove_old_word X s0 s2 _ rows rec r heap R out key idx ret a I2 Hr M1 T2 K2 I2' Avoid(Apart rec r Hr)Rest)(f_equal(fun st=>memory st a)F1)).
Qed.
End Qz2a74.

Module Qz2a75.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz19e7 Qz19e8 Qz14fd Qz1446 Qz14d4 Qz1445 Qz1665 Qz1661 Qz1666 Qz2a74 Qz1e Qzf Qzd Qzb Qz12c Qz1bd Qza12 Qze00 Qz819 Qz1603 Qz14fe Qz1d0 Qz14eb Qz9b Qz1dd.
Open Scope N_scope.
Theorem private_storage_remove_directory {F} X(origin s t:state 64 F)hp rows R out dir parts records zones key slot idx ret:
xgroup_inv X origin s hp rows R out ->accounts_inv s hp dir rows R X ->private_storage_apart rows R records zones ->
catalog_directory s hp dir parts records zones ->mapped s ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),t) ->
catalog_directory t hp dir parts records zones /\xgroup_inv X origin t hp rows R out /\accounts_inv t hp dir rows R X.
Proof.
intros Group Accounts Apart Dir M A K I Name Run.
destruct(xgroup_remove_with_accounts X origin s t hp rows R out dir key slot idx ret Group Accounts M A K I Run)as(Final & Out).
split;[|exact(conj Final Out)].
pose proof(proj2 Final)as(_ & _ & _ & _ & _ & H & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
apply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M D Be H (N.le_refl _) (or_introl eq_refl)Name).
intros b n Piece a W.
destruct Accounts as(Acc & _ & Owner).
assert(Away:forall c k,(R c k \/exists p q,rows p q /\instance_segments q c k) ->segment_apart b n c k).
{ intros c k Src;destruct Piece as[Tab|[(Known & ->)|(ad & kind & Known & Off & ->)]].
- apply(account_table_piece_apart s hp dir (prot_regions rows R X)(acc_vals rows)parts b n c k Owner Tab).
destruct Src as[L|(p & q & O & Sg)];[left;exact L|right;right;exists p,q;auto].
- exact(proj1(Apart c k Src)b Known).
- destruct(catalog_header_cover s hp parts records zones ad kind b (proj2(proj2(proj2(proj2(proj2 Dir)))))Known Off)as(v & len & Z & Start & End).
destruct(proj2(Apart c k Src)v len(ex_intro _ ad(ex_intro _ kind(conj Known Z))));unfold segment_apart;lia. }
refine(storage_remove_old_word X origin s t rows hp R out dir key slot idx ret a Group M Acc (accounts_outer s hp dir rows R X Owner) A K I _ _ Run).
- intros c k S;pose proof(Away c k(or_introl S));unfold segment_apart,contained_word in *;lia.
- intros p q Member(c & k & Seg & Cell);pose proof(Away c k(or_intror(ex_intro _ p(ex_intro _ q(conj Member Seg)))));unfold segment_apart,contained_word in *;lia.
Qed.
End Qz2a75.

Module Qz2a76.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Local Abbreviation remove_body := (function_body guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12 [strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qz257.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member remove_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz2a74 Qz1665 Qz1661 Qz1679 Qza0c.
End Qz2a76.

Module Qz2a77.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Import Qz15e4 Qz19d5 Qz19da Qz19d9 Qz160c Qz1661 Qz166d Qz166a Qz1666 Qz1665 Qz1669 Qz160e Qz1603 Qz81c Qz80b Qz176e Qz19d0 Qz15 Qz14eb Qz1773 Qz1509.
Local Abbreviation remove_body := (function_body guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12 [strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qz257.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member remove_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz19f9 Qz19cd Qz19ea Qz2a75 Qz2a76 Qz1666 Qz1665 Qz1661 Qz19e8 Qz1480 Qz14eb.
End Qz2a77.

Module Qz2a78.
Import Qz1480.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Import Qz15e4 Qz19d5 Qz19da Qz19d9 Qz160c Qz1661 Qz166d Qz166a Qz1666 Qz1665 Qz1669 Qz160e Qz1603 Qz81c Qz80b Qz176e Qz19d0 Qz15 Qz14eb Qz1773 Qz1509.
Import Qz1a28 Qz2a71 Qz19f9 Qz2a77 Qz19cd Qz1a19 Qz1a24.
Lemma workspace_scan_input {F}(s:state 64 F)bs tx buf arr msg owns X lo a:
account_scan_workspace s bs tx buf arr msg owns X ->
w2n bs<=w2n arr+128 ->index_scan_word owns lo bs arr buf a ->
exists b n,X b n /\contained_word b n a.
Proof.
intros (_ & _ & Prefix & _) Order (Low & Start & End & _).
exists(n2w 88),(w2n arr+128-88);split;[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz2a78.

Module Qz2a79.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176c Qza12 Qzc42 Qza0c.
Import Qz1a3c Qz1a4f Qz1a40 Qz166b.
Lemma writer_preserves_catalog_instance {F}(s t:state 64 F)hp top parts records zones more rs zs ix (X:word 64->N->Prop):
catalog_instance s hp parts records zones ix ->(forall b n,instance_segments ix b n ->X b n) ->
directory_growth hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
catalog_instance t top more rs zs ix.
Proof.
intros(R & Prot) Cov Growth Hi Dom Byte Keep;split.
- destruct R as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes ix)_ Live Hi Width eq_refl Dom Byte).
intros b n a P C;exact(Keep b n a(Cov b n P)C).
- intros b n P;exact(catalog_protected_region_after_growth hp parts records zones more rs zs b n (Prot b n P)(proj2(instance_span s hp ix b n R P)) Growth).
Qed.
End Qz2a79.

Module Qz2a7a.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Import Qz15e4 Qz19d5 Qz19da Qz19d9 Qz160c Qz1661 Qz166d Qz166a Qz1666 Qz1665 Qz1669 Qz160e Qz1603 Qz81c Qz80b Qz176e Qz19d0 Qz15 Qz14eb Qz1773 Qz1509.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Local Definition add_names:=Eval vm_compute in grow_preparation 18 [strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qz257.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member add_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz19e0 Qz14fd Qz19d5 Qz14eb Qz1665.
Import Qz19e9 Qz19e8 Qz19cd.
Import Qz19ea Qz19f8.
Import Qz2a79 Qz1a3e Qz1a4f Qz1a3c.
Local Example storage_add_keeps_true_index:
forallb(Qz257.entry_ok(builder_index_name true)add_member)(functions guestAst)=true /\keeps_key(builder_index_name true)add_member add_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem indexed_storage_add_preserves_ownership {F}(initial s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership X u dir packet) in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial add_body s ->
Tables s ->named_storage_index_covered s X ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
owned_query 20 X key ->owned_query 32 X slot ->
(exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key) ->

evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Base At EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape (Fit & Q) (_ & Qs) KeyOwned Run.
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (origin & src & R & Before & AI & _) & _) & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.

destruct(xgroup_add_storage_any X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)
as(top & rows' & R' & Grow & _ & _ & After & _).
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n top<=w2n heap_limit)by lia.
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof add_keys as All;apply List.forallb_forall with(x:=k) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (add_body,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_add_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[split|split].
- refine(registered_scan_transports_witness s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _ (fun ix=>Ic hp ix H) Names D Byte Words).
intros parts records zones old fresh ((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) Dir B T Group Sep.
destruct KeyOwned as(outer & SlotField & Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(row_binding_member s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs & peer & ys & Eq & (_ & Field) & Width & Stride).
change(gas_cell s tx 32=Word(table_address peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _ (or_intror Member))))as Ready.
destruct(indexed_row_key_owned s hp peer key Ready Indexed)as(_ & Read).
change(table_bytes peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,query_words key 20 a ->exists b n,parts b n /\contained_word b n a).
{ intros a A;destruct(Read a A)as(b & k & Seg & Cell);destruct(Sep peer(in_or_app _ _ _ (or_intror Member))b k Seg)as((p & len & Known & Low & High) & _).
exists p,len;split;[exact Known|unfold contained_word in *;lia]. }
destruct(storage_add_returns_private_group X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs
Sites Run)as(h & more & rs & zs & reg' & owners' & Le & Step & End & Sep' & Live & Owner).
pose proof(proj1 End)as Ph;unfold heap_ptr_at in Ph,P;rewrite P in Ph;injection Ph as <-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(writer_preserves_catalog_instance s t hp top parts records zones more rs zs st X CI (Coverage hp st H Named(proj1 CI)) Step (proj1 Span) D Byte Words)]]]]].
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover (fun ix=>Ic hp ix H) Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End Qz2a7a.

Module Qz2a7b.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Import Qz15e4 Qz19d5 Qz19da Qz19d9 Qz160c Qz1661 Qz166d Qz166a Qz1666 Qz1665 Qz1669 Qz160e Qz1603 Qz81c Qz80b Qz176e Qz19d0 Qz15 Qz14eb Qz1773 Qz1509.
Local Abbreviation remove_body := (function_body guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12 [strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qz257.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member remove_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz19f9 Qz19cd Qz19ea Qz2a75 Qz2a76 Qz1666 Qz1665 Qz1661 Qz19e8 Qz1480 Qz14eb.
Import Qz2a79 Qz1a3e Qz1a4f Qz1a3c.
Local Example storage_remove_keeps_true_index:
forallb(Qz257.entry_ok(builder_index_name true)removal_member)(functions guestAst)=true /\keeps_key(builder_index_name true)removal_member remove_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem indexed_storage_remove_preserves_ownership {F}(initial scan s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership X u dir packet) in
mapped initial ->reached Qz15.entry_call initial storage_outer_tail scan ->reached storage_outer_tail scan remove_body s ->
Tables s ->named_storage_index_covered s X ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
evaluate(remove_body,s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Root At EntryTables Coverage Stable Cover Ic Wc Run.
destruct(remove_entry_caller initial scan s(proj1 M)Root At)as(caller & key & slot & idx & _ & _ & _ & Ad & Sl & Id & _).
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (origin & src & R & Before & AI & _) & _) & _).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Ms.

destruct(xgroup_remove_with_accounts X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After & _).
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n hp<=w2n heap_limit)by lia.
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof removal_keys as All;apply List.forallb_forall with(x:=k) in All;[|cbn [List.In] in In |- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (remove_body,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_remove_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[split|split].
- refine(registered_scan_transports_witness s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _ (fun ix=>Ic hp ix H) Names D Byte Words).
intros parts records zones old fresh ((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) Dir B T Group Sep.
destruct(private_storage_remove_directory X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id (Names (strlit "bal_accounts") ltac:(cbn;tauto)) Run)as(End & Live & Owner).
exists parts,records,zones;split;[apply directory_growth_refl|split;[exact End|split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(writer_preserves_catalog_instance s t hp hp parts records zones parts records zones st X CI (Coverage hp st H Named(proj1 CI)) (directory_growth_refl _ _ _ _) (N.le_refl _) D Byte Words)]]]]].
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover (fun ix=>Ic hp ix H) Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End Qz2a7b.

Module Qz2a7c.
Import Qz2669.
Import Qz1480.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Import Qz15e4 Qz19d5 Qz19da Qz19d9 Qz160c Qz1661 Qz166d Qz166a Qz1666 Qz1665 Qz1669 Qz160e Qz1603 Qz81c Qz80b Qz176e Qz19d0 Qz15 Qz14eb Qz1773 Qz1509.
Import Qz1a28 Qz2a71 Qz19f9 Qz2a77 Qz19cd Qz1a19 Qz1a24.
Import Qz2a78 Qz1a56 Qz2a7a Qz2a7b.
Theorem indexed_storage_workspace_add {F}(initial s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial (function_body guestFn_add_storage_write) s ->
Tables s ->index_message_separation s msg ->account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
owned_query 20 X key ->owned_query 32 X slot ->
(exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key) ->

evaluate((function_body guestFn_add_storage_write),s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\account_scan_workspace t bs tx buf arr msg owns X /\(index_scan_observations s t tx (index_scan_word owns lo bs arr buf) /\transaction_outer_words s t tx /\owns_kept X s t).
Proof.
intros owns Tables M Base At Ts Sep Work Order Ad Sl Id Value Shape Q S Key Run.
pose proof Work as (_ & _ & _ & Index & Cover).
set(all_words:=fun a=>exists b n,X b n /\contained_word b n a).
destruct(indexed_storage_add_preserves_ownership initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X all_words M Base At (proj1 Ts) (proj1(proj2 Ts)) Sep Cover
(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W) Ad Sl Id Value Shape Q S Key Run)as(End & Desc & Words).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof ProofBatch0078.Qz19f9.add_keys as All.
apply List.forallb_forall with(x:=builder_index_name false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey).
pose proof(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct End as(Post & Stable).
destruct Qz2a7a.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run)as TrueName.
assert(Keep:owns_kept X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(indexed_storage_writer_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep) Stable)|split].
- eapply(storage_workspace_word_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(transaction_outer_from_workspace s t bs tx msg fence first owns X (proj1(proj1 Ts)) Cover Keep) Keep)].
split;[exact Desc|];intros a W;apply Words;exact(workspace_scan_input s bs tx buf arr msg owns X lo a Work Order W).
Qed.
Theorem indexed_storage_workspace_remove {F}(initial scan s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
mapped initial ->reached Qz15.entry_call initial storage_outer_tail scan ->reached storage_outer_tail scan (function_body guestFn_remove_storage_write) s ->
Tables s ->index_message_separation s msg ->account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
evaluate((function_body guestFn_remove_storage_write),s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\account_scan_workspace t bs tx buf arr msg owns X /\(index_scan_observations s t tx (index_scan_word owns lo bs arr buf) /\transaction_outer_words s t tx /\owns_kept X s t).
Proof.
intros owns Tables M Root At Ts Sep Work Order Run.
pose proof Work as (_ & _ & _ & Index & Cover).
set(all_words:=fun a=>exists b n,X b n /\contained_word b n a).
destruct(indexed_storage_remove_preserves_ownership initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X all_words M Root At (proj1 Ts) (proj1(proj2 Ts)) Sep Cover
(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W) Run)as(End & Desc & Words).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Ms.
pose proof Qz2a77.removal_keys as All.
apply List.forallb_forall with(x:=builder_index_name false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey).
pose proof(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct End as(Post & Stable).
destruct Qz2a7b.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run)as TrueName.
assert(Keep:owns_kept X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(indexed_storage_writer_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep) Stable)|split].
- eapply(storage_workspace_word_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(transaction_outer_from_workspace s t bs tx msg fence first owns X (proj1(proj1 Ts)) Cover Keep) Keep)].
split;[exact Desc|];intros a W;apply Words;exact(workspace_scan_input s bs tx buf arr msg owns X lo a Work Order W).
Qed.
End Qz2a7c.

Module Qz2a7d.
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
Import Qz9af Qz19ce Qz167e Qzc81 Qzb1b Qz257.
Import Qz166b Qz197e Qz13fb Qz13f7 Qz15.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd7d Qzd80 Qz197e ProtectedGlobal Qz2ef Qz96 Qz19cf Qz19d0 Qz1773 Qz19d2 Qz18cb Qz19d3 Qz176e Qz14fe.
Import panLang.
Import Qz3c6 Qz143f Qz795 Qz19d4.
Import Qz15e4 Qz19d5 Qz19da Qz19d9 Qz160c Qz1661 Qz166d Qz166a Qz1666 Qz1665 Qz1669 Qz160e Qz1603 Qz81c Qz80b Qz176e Qz19d0 Qz15 Qz14eb Qz1773 Qz1509.
Import Qz1a28 Qz2a71 Qz19f9 Qz2a77 Qz19cd Qz1a19 Qz1a24.
Import Qz197f Qz1210 Qz176f.
Lemma indexed_storage_workspace_query {F}(s:state 64 F)bs tx buf arr msg fence first owns X addr outer:
runtime_tables_owning s bs tx msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
gas_cell s tx 32=Word outer ->indexed_row_key s outer addr ->owned_query 20 X addr.
Proof.
intros Runtime (_ & _ & _ & _ & Cover) Slot Key.
pose proof Runtime as(hp & os0 & fs0 & ws0 & H & _).
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & B & T & W & Group & _).
set(spec:=Build_record_table 32 20 24 8).
destruct(row_binding_member s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs & r & ys & Eq & (_ & Field) & Width & _).
change(gas_cell s tx 32=Word(table_address r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(indexed_row_key_owned s hp r addr (proj1(proj1 Group r Member)) Key)as(Fit & Words).
change(table_bytes r=20)in Width;rewrite Width in Fit,Words;split;[exact Fit|].
intros a Q;apply(Cover hp os fs ws H B T W Group a);right;right;right.
destruct(Words a Q)as(b & len & Seg & Cell);exists r,b,len;auto.
Qed.
End Qz2a7d.

Module Qz2a7e.
Import Qz147f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1480 Qz9f1 Qz7b1 Qz192 Qz7b2 Qza0 Qz7f7 Qz7f8 Qz1dd Qzf Qzd Qz1d0 Qz1e3.

Import Qz1667 Qz1679 Qz1678.
Example checked_storage_scan_scopes:
checked_frame_control storage_inner_marker (listed_builder_call builder_storage_readers) storage_outer_tail=true /\
checked_frame_control(fun _=>false)builder_storage_call builder_storage_scan=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem storage_outer_frame_from_scans {F}(initial s:state 64 F) P:
code initial=guest_table ->reached Qz15.entry_call initial storage_outer_tail s ->
(forall inner,reached storage_outer_tail s builder_storage_scan inner ->P(state_frame inner) ->
normal_frame builder_storage_scan inner P builder_storage_scan) ->
normal_frame storage_outer_tail s P storage_outer_tail.
Proof.
intros Code Root Inner;pose proof(path_code _ _ Code _ _ Root)as C.
assert(Read:returning_frame_calls storage_outer_tail s P (listed_builder_call builder_storage_readers)).
{ intros f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold listed_builder_call in IsCall;apply existsb_exists in IsCall as(name & Listed & Name).
apply bool_decide_spec in Name;subst name.
change(List.In f [strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:state_frame off=state_frame on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item). exact(pure_frame (function_body guestFn_htab_item) eq_refl on off _ (path_code _ _ C _ _ At) Exec).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq). exact(pure_frame (function_body guestFn_u256_eq) eq_refl on off _ (path_code _ _ C _ _ At) Exec). }
refine(checked_normal_frame_control storage_outer_tail s P C storage_inner_marker (listed_builder_call builder_storage_readers) Read _ storage_outer_tail(proj1 checked_storage_scan_scopes)).
intros p Mark inner t r At Run Normal Pin.
pose proof(initialized_storage_inner_site initial inner p Code(reached_trans _ _ _ _ _ _ Root At)Mark)as Eq;subst p.
exact(Inner inner At Pin inner t r(reached_root _ _)Run Normal Pin).
Qed.
End Qz2a7e.

Module Qz2a7f.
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
Import Qz1676 Qz1480 Qz7b1 Qz33f Qz350 Qz342 Qz310 Qz248 Qz30f Qza0 Qz1d6 Qzb Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1e3.

Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Qz1677 Qz1676 Qz147a Qz7ff Qz351 Qz147f.

Import Qz167e Qz1679 Qz7fa Qz151f.
Local Opaque evaluate guest_table guestAst.
Local Example inner_storage_index_caller_checks:
excludes_site(disallowed_parent storage_index_head no_origin)(fun _=>true)builder_storage_scan=true /\storage_index_head builder_storage_scan=false /\forallb(excluded_entry storage_index_marker builder_children)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma inner_storage_index_caller_address {F}(initial s en:state 64 F)addr:
code initial=guest_table ->reached Qz15.entry_call initial builder_storage_scan s ->
reached builder_storage_scan s index_body en ->has_word en(strlit "addr")addr ->
eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct storage_index_caller_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
destruct inner_storage_index_caller_checks as(Allowed & Off & Closed).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents builder_storage_scan s en index_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(checked_local_at_site storage_index_marker builder_children(strlit "s2")builder_storage_scan s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite <-Same.
Qed.
Local Example inner_add_entry_caller_checks:
excludes_site(disallowed_parent storage_write_entry no_origin)(fun _=>true)builder_storage_scan=true /\storage_write_entry builder_storage_scan=false /\forallb(excluded_entry add_mark builder_children)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma inner_add_entry_caller_address {F}(initial s en:state 64 F)addr:
code initial=guest_table ->reached Qz15.entry_call initial builder_storage_scan s ->
reached builder_storage_scan s add_body en ->has_word en(strlit "addr")addr ->
eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct add_site_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
destruct inner_add_entry_caller_checks as(Allowed & Off & Closed).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents builder_storage_scan s en add_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(checked_local_at_site add_mark builder_children(strlit "s2")builder_storage_scan s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite <-Same.
Qed.
End Qz2a7f.
