From Candidate Require Import ProofBatch0000 ProofBatch0009 ProofBatch0004 ProofBatch0022 ProofBatch0046 ProofBatch0054 ProofBatch0024 ProofBatch0014 ProofBatch0015 ProofBatch0016 ProofBatch0003 ProofBatch0007 ProofBatch0036 ProofBatch0027 ProofBatch0045 ProofBatch0005 ProofBatch0006 ProofBatch0057 ProofBatch0056 ProofBatch0023 ProofBatch0035 ProofBatch0020 ProofBatch0001 ProofBatch0019 ProofBatch0074 ProofBatch0018 ProofBatch0025 ProofBatch0010 ProofBatch0076 ProofBatch0013 ProofBatch0047 ProofBatch0077 ProofBatch0063 ProofBatch0064 ProofBatch0055 ProofBatch0066 ProofBatch0073 ProofBatch0069 ProofBatch0053 ProofBatch0043 ProofBatch0068 ProofBatch0051 ProofBatch0044 ProofBatch0071 ProofBatch0067 ProofBatch0038 ProofBatch0039 ProofBatch0052 ProofBatch0033 ProofBatch0072 ProofBatch0026 ProofBatch0030 ProofBatch0059 ProofBatch0011 ProofBatch0037 ProofBatch0058 ProofBatch0042 ProofBatch0012 ProofBatch0021 ProofBatch0034 ProofBatch0048 ProofBatch0031 ProofBatch0041 ProofBatch0061 ProofBatch0070 ProofBatch0049 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0028 ProofBatch0008 ProofBatch0032 ProofBatch0065 ProofBatch0060 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Qz1980.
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
Import Qz1972 Qz1970 Qz2da Qz255 Qzef6 Qz1252 Qz12dc Qz17d0 Qz1929 Qz1971 Qz196f Qz196e Qz2ef Qz30f Qz489 Qz487 Qz197c Qze0d.
Import Qz972 Qz120a Qz1209 Qz1226 Qz13c1 Qz1257 Qz1d6 Qz95a Qz2d0 Qzee9 Qz959.
Import alignment.
Import Qz18b9 Qz176e Qz1569 Qz176f Qz1210 Qzdff Qzd81 Qzf0f Qza0c Qz18d2 Qz1208 Qza12 Qzd74 Qz1509 Qz13fc Qz1cb Qzec Qz1566 Qz819 Qze12 Qz1508 Qz9b Qz14fd.
Import Qz197f Qzc45 Qzd7b Qz84d Qz89e.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition return_area(s:state 64 F)(dst:word 64)(size:N):=
w2n packet<=w2n dst /\(forall hp,heap_ptr_at s hp ->w2n dst+size<=w2n hp) /\
rows_avoid_buffer s bs tx msg owns dst size /\
return_buffer_catalog s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem reused_area_result(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
(gas_cell t ev 144=gas_cell s ev 144 /\gas_cell t ev 216=gas_cell s ev 216 /\return_area t dst(w2n cap)) /\(registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits (After & Bounds & Separated & Catalog) Run (Tables & Original).
pose proof Tables as(hp & os & fs & ws0 & Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _).
pose proof(Bounds hp Ptr)as Fit.
pose proof(returned_retdata_body_length s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(source_work_total statement_steps(function_body guestFn_set_retdata)s)as(k & Work).
destruct(reused_retdata_body s t ev dst cap len rv k (proj1 M) Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia) Run Work)
as(_ & Keys & _ & Keep).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(scratch_frame_slot_disjoint ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables Ptr)as(old & fresh & warm & Block & Tx & Warm & Gr & Recover).
assert(KeepLookup:forall os fs warm,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((os++fs)++warm) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a [B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold contained_word in *;try lia;try(left;lia).
+ destruct(proj1(proj1 G0 r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
+ pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold segment_apart in Far;destruct Far;[right|left];lia. }
assert(C:return_buffer_catalog t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(area_edits_keep_buffer s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)
_ M Catalog Ptr Top (N.le_refl _) Tables Separated ltac:(lia) _ (Keys _)(Keys _) Dom Byte Outside).
intros h parts records zones idx D Name Ready (Saved & Written & IX) Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i [144;216] ->gas_cell t ev i=gas_cell s ev i).
{ pose proof Fr as(Floor & Roof & _);change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?frame_slot_offset in * by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+ intros h H;unfold heap_ptr_at in Top,H;rewrite Top in H;injection H as <-;exact Fit.
+ split;[|exact C].
exact(runtime_row_property_return s t bs tx msg fence first hp hp owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart dst(w2n cap)b len)
Tables Ptr (N.le_refl _) Dom Byte Separated KeepLookup).
- split;[split|].
+ apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+ destruct C as(h & parts & records & zones & o & f & ix & End & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Registered & _) & IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+ intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem reused_area_step(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(reused_area_result s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Qz1980.

Module Qz1981.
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
Import Qz1972 Qz1970 Qz2da Qz255 Qzef6 Qz1252 Qz12dc Qz17d0 Qz1929 Qz1971 Qz196f Qz196e Qz2ef Qz30f Qz489 Qz487 Qz197c Qze0d.
Import Qz972 Qz120a Qz1209 Qz1226 Qz13c1 Qz1257 Qz1d6 Qz95a Qz2d0 Qzee9 Qz959.
Import alignment.
Import Qz18b9 Qz176e Qz1569 Qz176f Qz1210 Qzd81 Qzf0f Qza0c Qz18d2 Qz1208 Qza12 Qzd74 Qz1509 Qz13fc Qz1cb Qzec Qz1566 Qz819 Qze12 Qz1508 Qz9b Qz14fd.
Import Qz1980 Qz197f Qz197e Qz1565 Qz14fe Qz14eb Qz166d Qzc42 Qz145a Qz14d4 Qzdff.

Theorem fresh_registered_return_area {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M (Tables & Catalog) Owned [H Top Al Grow BG TG Dom Byte Older] End Accounts Index.
pose proof Tables as(h & os & fs & ws0 & Ptr & A & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold heap_ptr_at in Top,Hh;rewrite Top in Hh;injection Hh as <-;exact End.
- split.
+ refine(runtime_row_property_return s t bs tx msg fence first hp top owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart hp size b len)
Tables H (proj1 Grow) Dom Byte _ _).
* intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
right;exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg))).
* intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r & b & len & I & Seg & C)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & Limit);lia.
+ pose proof Catalog as(h & parts0 & records0 & zones0 & o & f & ix & Hh & D0 & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
assert(Rt:instance_ready t top ix).
{ refine(joint_ready_frame s t hp top ix Ready (proj1 Grow) Dom Byte _).
intros b len a Seg In;apply Older;pose proof(instance_span s hp ix b len Ready Seg);unfold contained_word in *;lia. }
refine(transport_growing_packet_catalog s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as <-.
assert(Pieces:forall b n0,directory_read_piece s hp dir parts records zones b n0 ->forall a,contained_word b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(directory_piece_bounds s hp dir parts records zones Dir b n0 Piece);unfold contained_word in *;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply directory_growth_refl|split]].
* exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Top (proj1 Grow)(or_introl eq_refl)Accounts Pieces).
* split.
-- intros b n0 a ((q & length & Known & Lower & Upper) & Far) In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir))) q length Known);unfold contained_word in *;lia.
-- split;[exact Registered|split].
++ intros b len Piece;left;exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len
(directory_read_piece_origin s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++ intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(reusable_address_unique t top top r ix(fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ Rt));congruence).
subst r;left;exact(proj2(instance_span s hp ix b len Ready Seg)).
Qed.
End Qz1981.

Module Qz1982.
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
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qz96 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz2ef Qz1636 Qz162b.
Import Qz1707 Qza0.
Import Qza12 Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f Qze32.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz15cf Qz161b Qz15da Qz2c1 Qz15f2.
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
Import Qz1737 Qze03 Qze2a Qze00.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz174a Qz1793 Qz1792 Qz3c6 Qzdd1 Qz191 Qz12a Qzd93 Qz769 Qz257 Qzc7 Qz1252 Qz1e Qz281 Qzd6c.
Local Opaque guest_table guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:word_heap):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:function_body guestFn_rollback_child_access=Seq(trunc_call 168 264)(Seq(trunc_call 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition access_allow f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qz257.entry_ok k access_allow)(functions guestAst) &&
Qz257.keeps_key k access_allow(function_body guestFn_rollback_child_access))
[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
(* rollback_child_access keeps rollback_live, given the actual placement of the two child tables it truncates:
   each is a journal region whose cells are apart from the witness footprint of the entry state. *)


Import Qz17d3 Qz1629 Qz162b Qz1210.


(* set_retdata with the smaller witness footprint: the buffer need only miss the rows rollback_live relies on. *)
End Qz1982.

Module Qz1983.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1976 Qz174a Qz1936 Qzd6c Qzd77 Qz136 Qz196f Qz196e Qzd9f Qz1e Qz257 Qz258 Qz1720 Qz1977 Qz197b Qz197a Qz972 Qz2d0 Qzee9 Qz12dc Qzd Qzf Qz1252 Qz483 Qz200 Qz281 Qzd80 Qzb Qz3c6 Qze74 Qz377 Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qzc4 Qz15 Qz120a Qz1209 Qz1226 Qzdfe Qz1a0 Qz9b Qz1981 Qza0.

Import Qz1793 Qz17d3 Qz1982 Qz1208 Qz6f Qzeb.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


End Reuse.
End Qz1983.

Module Qz1984.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1976 Qz174a Qz1936 Qzd6c Qzd77 Qz136 Qz196f Qz196e Qzd9f Qz1e Qz257 Qz258 Qz1720 Qz1977 Qz197b Qz197a Qz972 Qz2d0 Qzee9 Qz12dc Qzd Qzf Qz1252 Qz483 Qz200 Qz281 Qzd80 Qzb Qz3c6 Qze74 Qz377 Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.









End Footprints.
End Qz1984.

Module Qz1985.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1976 Qz174a Qz1936 Qzd6c Qzd77 Qz136 Qz196f Qz196e Qzd9f Qz1e Qz257 Qz258 Qz1720 Qz1977 Qz197b Qz197a Qz972 Qz2d0 Qzee9 Qz12dc Qzd Qzf Qz1252 Qz483 Qz200 Qz281 Qzd80 Qzb Qz3c6 Qze74 Qz377 Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qzc4 Qz15 Qz120a Qz1209 Qz1226 Qzdfe Qz1a0 Qz9b Qz1981 Qza0.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.



End Footprints.
End Qz1985.

Module Qz1986.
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

Import Qz1973 Qz1983 Qz1982 Qz1793 Qz3c6 Qz191 Qzd93 Qzdd1 Qz769 Qz1976 Qz1984 Qz1985 Qz1720 Qz197b Qzc4.
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| matched_access_case child rv:has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
handled_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv))
| empty_merge_case ev rv:active_child s ev ->frame_record ev ->empty_merge_input s ev ->
handled_child_return s (function_body guestFn_incorporate_child_on_success)(Some(panSem.Return rv))
| clear_retdata_case ev rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")(n2w 0) ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| grow_retdata_case ev len cap rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv)).

Import Qz1029.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

Let footprint (s:state 64 F):=wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| simple_child_case p r:handled_child_return s p r ->placed_child_return s p r
| reuse_retdata_case ev len cap dst rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 ->
(forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->
placed_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| truncate_child_case child rv:has_word s(strlit "child")child ->
(exists bytes nodes order cap,let tab:=load_table(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\
disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
(forall u,evaluate(trunc_call 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=load_table(memory u)child 176 in
@journal_region F tab bytes nodes order cap(memory u) /\disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
placed_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv)).






End Finish.
End Qz1986.

Module Qz1987.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz174a Qz17d1 Qz1969 Qz17cf Qz47c Qz47d Qz12dc Qz487 Qz1e3 Qza0 Qz1e Qzd Qzf Qz1d0 Qz489 Qz30f Qz1dd Qzd80 Qzd77 Qzd6c Qz196b Qz1749 Qz17cd Qz196d Qz1986 Qz1976 Qz1972 Qz377 Qz2d0 Qz206 Qz2ef Qzb Qz12c Qz202.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.









End ChildArm.
End Qz1987.

Module Qz1988.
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
Import Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Import Qz1936 Qzef2 Qz258 Qz489 Qz202 Qz275 Qz12c Qzb Qz1dd.
Import Qz1967 Qz140e Qz6eb ProtectedGlobal.
Import Qz1968 Qz196c Qz196a Qz174a Qz1969 Qz196b Qz47c Qz47d Qz1749 Qzf58 Qz207 Qz70 Qz203 Qz2c4 Qz206 Qz166.
Definition rollback_priced_dispatch {F}(s:state 64 F):Prop:=exists op ev rec,
eval s frame_opcode_fetch=Some(ValWord op) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec /\
((exists fuel,opcode_effect_check stack_effect fuel op=true) \/95<=w2n op<=127).
Import Qz1987 Qz2d0 Qz377.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.


End DriverRollback.
End Qz1988.

Module Qz1989.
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

Import Qz196b.

(* finish_branches keeping the root finish run in the stop branch. *)
Theorem finish_branches_root {F}(mid fin:state 64 F):has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,reached frame_finish_select mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
((has_word fin(strlit "go")(n2w 0) /\evaluate(root_finish,ep)=(None,fin)) \/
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
- left;exact(conj(root_finish_clears_go ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run kind_test root_finish child_arm ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qz1989.

Module Qz198a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz174a Qz17d1 Qz1969 Qz17cf Qz47c Qz47d Qz12dc Qz487 Qz1e3 Qza0 Qz1e Qzd Qzf Qz1d0 Qz489 Qz30f Qz1dd Qzd80 Qzd77 Qzd6c Qz196b Qz1749 Qz17cd Qz196d Qz1986 Qz1976 Qz1972 Qz377 Qz2d0 Qz206 Qz2ef Qzb Qz12c Qz202.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1987 Qz1989 Qz196b.
Import Qz280.


Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

(* reached_finish_step keeping, in the stop branch, the live epilogue state and the root finish run. *)



End ChildArmRoot.
End Qz198a.

Module Qz198b.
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
Import Qz140e Qz6eb ProtectedGlobal.
Import Qz1967 Qz1968 Qz1935 Qz1937.

(* The priced stack-effect and PUSH dispatches keep the floored rollback invariant. *)
Theorem floored_stack_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s op).
intros z r Exec Good.
pose proof(opcode_rollback_keys en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold opcode_effect_check in Static;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Exec.
assert(Flow:launch_flow r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction).
destruct(stack_phrase_catalog_footprint p en z ev rec fuel r Static M Fr (startup_stack_data s en ev rec eq_refl Stack)Exec Flow)
as(S & K & W);split;[|exact S].
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After en z p r (floored_live_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Exec);
[|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.

Theorem floored_push_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s (n2w b)).
intros z r Exec Good.
destruct(push_dispatch_catalog b en z ev rec hp r Range eq_refl M Fr
(startup_stack_data s en ev rec eq_refl Stack) H Max Exec Good)as(S & Keys & Words).
split;[|exact S].
pose proof(push_byte_route b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(dispatch_route _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(full_globals_sound key (preserves_key key 8)(preserves_key_sound key 8)
(Qz6eb.push_leaf b) _ en z r (proj1 M) Exec).
cbn[Qz6eb.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(floored_live_heap s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End Qz198b.

Module Qz198c.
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
Import Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Import Qz1936 Qzef2 Qz258 Qz489 Qz202 Qz275 Qz12c Qzb Qz1dd.
Import Qz1967 Qz140e Qz6eb ProtectedGlobal.
Import Qz1968 Qz196c Qz196a Qz174a Qz1969 Qz196b Qz47c Qz47d Qz1749 Qzf58 Qz207 Qz70 Qz203 Qz2c4 Qz206 Qz166.
Import panLang.
Import Qz15 Qzd Qzf Qz1e Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Qzf0e Qz13fd Qz1910 Qz1911 Qz9b Qz1a0 Qze14.
Import Qz1412 Qz1414 Qz1914 Qz1417.
Import Qzef1 Qzc4 Qz1410 Qz1915 Qz1918 Qz1919.
Import Qz1925.
Import Qz1927 Qz1926 Qz1923 Qzf40 Qzf1d Qzf4c Qz352.
Import finite_map alist.
Import extra.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz202 Qz33e Qz206 Qz203 Qz275 Qz207 Qz479 Qz459 Qz1e3.
Import Qzeb Qz205 Qz47a Qza0 Qz200 Qz6f Qz2e4 Qza1.
Import Qz47b.
Import Qz255 Qz1de Qz47c Qz476 Qz30c Qz37d Qz257 Qzc7.
Import Qz474 Qz22 Qzb1 Qz197 Qz47d Qz8a Qz2de.
Import Qz1988 Qz198a Qz280 Qzf16 Qz1928 Qz47e.
Import Qz1987 Qz1989 Qz196b.

Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

(* The driver return: the rollback invariant at the returned state, or a live epilogue whose root finish reaches the returned frame. *)


End DriverRollbackReturn.
End Qz198c.

Module FlooredDriverReturn.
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
Import Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Import Qz1936 Qzef2 Qz258 Qz489 Qz202 Qz275 Qz12c Qzb Qz1dd.
Import Qz1967 Qz140e Qz6eb ProtectedGlobal.
Import Qz1968 Qz196c Qz196a Qz174a Qz1969 Qz196b Qz47c Qz47d Qz1749 Qzf58 Qz207 Qz70 Qz203 Qz2c4 Qz206 Qz166.
Import panLang.
Import Qz15 Qzd Qzf Qz1e Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Qzf0e Qz13fd Qz1910 Qz1911 Qz9b Qz1a0 Qze14.
Import Qz1412 Qz1414 Qz1914 Qz1417.
Import Qzef1 Qzc4 Qz1410 Qz1915 Qz1918 Qz1919.
Import Qz1925.
Import Qz1927 Qz1926 Qz1923 Qzf40 Qzf1d Qzf4c Qz352.
Import finite_map alist.
Import extra.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.

Import Qz202 Qz33e Qz206 Qz203 Qz275 Qz207 Qz479 Qz459 Qz1e3.
Import Qzeb Qz205 Qz47a Qza0 Qz200 Qz6f Qz2e4 Qza1.
Import Qz47b.
Import Qz1de Qz47c Qz476 Qz30c Qz37d Qz257 Qzc7.
Import Qz474 Qz22 Qzb1 Qz197 Qz47d Qz8a Qz2de.
Import Qz1988 Qz198a Qz280 Qzf16 Qz1928 Qz47e.
Import Qz1987 Qz1989 Qz196b.
Import Qz1967 Qz1968 Qz1935 Qz1937.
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
Import Qz1936 Qz17cd Qz1934.
Import Qz1935 Qz1937 Qz198b Qz198c Qz1989.

Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

(* The finish step for the floored invariant, with the completed child arm as a premise. *)
Theorem floored_finish_step root(start a b:state 64 F):
mapped start ->reached root start frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->P a ->
(forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached frame_finish_select a child_arm ep ->
P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
(exists ep,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(finish_branches_root a b Done Run)as(ep & _ & Epi & Br).
pose proof(epilogue_floored a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop & RootRun)|(_ & ArmSite & Arm)];[left;exists ep;exact(conj(mapped_preserved _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.

(* The floored rollback invariant across the whole driver; the non-priced dispatches and the completed child arm stay as explicit residuals. *)
Theorem floored_driver_return(s t:state 64 F)rv lower:mapped s ->P s ->
(forall a b,reached driver s frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->P a ->P b) ->
(forall a ep fin,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
P t \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame y=state_frame fin).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y)
by(intros x y E;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,state_frame y=state_frame x ->G x ->G y).
{ intros x y E [Px|(ep & fin & Me & Pe & Rr & Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(driver_continuing_invariant P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(iteration_launch_results driver s x y(path_code _ _ (proj1 M) _ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(floored_finish_step driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))
as[(ep & Me & Pe & Rr)|Pf].
+ split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin(strlit "done")(strlit "go")(n2w 0) ltac:(discriminate)(root_finish_clears_go ep fin Rr))as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
+ exact(floored_stack_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo
Before After La Check Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body).
+ rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.

Module Qz198e.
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
Import Classical.
Open Scope N_scope.
Import Qza1 Qza0 Qzd Qzf Qza0c Qzc46 Qza12 Qz1bd Qz819 Qz96 Qz257 Qz248 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qz4f8 Qz2d0 Qzda3 Qzf7b Qz1e Qz2ef Qzc7 Qz27d Qz26 Qz312 Qz2c4 Qz136 Qz12c Qz1a0 Qz15 Qz1d0 Qz1e3.
Import Qz1762 Qz17e2 Qz174a Qzdfe Qzed2 Qzd81 Qz9b Qzd6c.
Local Opaque guest_table guestAst evaluate.
(* P5 head seed: the quiet system frame_start keeps the journal globals and the block/transaction pointers,
   so the rollback invariant at a launch carries to the first driver head. *)
Definition start_key_check(key:mlstring):bool:=
forallb(Qz257.entry_ok key exc_allow)(functions guestAst) &&Qz257.keeps_key key exc_allow exception_fn.
Example start_key_checks:start_key_check journal_key=true /\start_key_check(strlit "journal")=true /\
start_key_check(strlit "journal_cap")=true /\start_key_check(strlit "bs")=true /\start_key_check(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_frame_start_key {F}(s t:state 64 F) child rec ret key:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->quiet_system_message s child ->start_key_check key=true ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold start_key_check in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(frame_start_path _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(quiet_prologue_data s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@memory_globals F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@memory_globals F)Res)as R.
assert(KG:forall k,Qz257.keeps_key k exc_allow exception_fn=true ->forallb(Qz257.entry_ok k exc_allow)(functions guestAst)=true ->
FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(run_keeps_key _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb & Cb).
destruct(startup_tail_writes before last rec ret Cb Tail)as(Gl & _).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem launch_start_key {F}(x y:state 64 F) child rec key:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
start_key_check key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),frame_start_lookup in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:memory_globals y=memory_globals z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(quiet_frame_start_key en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
Qed.
End Qz198e.

Module Qz198f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1564 Qz1576 Qzdf8 Qz9a8 Qzd7f Qzd97 Qz84d Qz848 Qzd78 Qzd77 Qza01 Qza0 Qzc7 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz12c Qzd7b Qzd79 Qzb Qz80b.
Import Qz157c Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a.
Import Qza0c Qza12 Qz1a0 Qz81e Qzd8c Qz136 Qz16f6 Qz9b Qzc45 Qz89e.
Import Qz194e Qz1962 Qz194c Qz1961 Qz194d Qz1777 Qz1965 Qz1963 Qz174a Qz19f Qz1bd Qzd6c Qzed2 Qz96 Qz819 Qzd80.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import asm.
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
Import Classical.
Import Qza1 Qza0 Qzd Qzf Qza0c Qzc46 Qza12 Qz1bd Qz819 Qz96 Qz257 Qz248 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qz4f8 Qz2d0 Qzda3 Qzf7b Qz1e Qz2ef Qzc7 Qz27d Qz26 Qz312 Qz2c4 Qz136 Qz12c Qz1a0 Qz15 Qz1d0 Qz1e3.
Import Qz1762 Qz17e2 Qz174a Qzdfe Qzed2 Qzd81 Qz9b Qzd6c.
Local Opaque guest_table guestAst evaluate.
Import Qz1963 Qz1747 Qz172c Qz1657 Qz1210 Qzd7d Qz281 Qz1639 Qzed2.
Import Qz1964 Qz1626 Qze32 Qz162f Qz15fd Qz162b Qz1629.
Import Qz1762 Qz13c7 Qz87e Qz87a.
Import Qzc46 Qz12dc Qz376 Qzee5 Qzda1 Qz362 Qz374 Qzda3 Qzf7b Qz27d.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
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
Import Qz342 Qz26 Qz30c Qz310 Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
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
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcc0 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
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
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16b1 Qz16b0 Qze Qz16ae.
Import Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4.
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
Import Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz256 Qz957.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz170b Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qzf1f Qz769 Qz136 Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f Qzd6c.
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
Import Qz1966 Qz198e Qz1965 Qz17e2 Qz1762 Qz1963.

(* seed_rollback_live keeping the rollback_live_w witness with no registered storage tables. *)
Lemma seed_rollback_live_w {F}(x:state 64 F) bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
active_message_tables x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->
launch_rollback_seed x tx log address ->
exists hp old fresh warm,rollback_live_w x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z & J & C) & AF & LF & _ & Slot & Leaf & Roots).
exact(rollback_empty_message_entry x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia) Z J C Slot Leaf
(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp) end)).
Qed.

(* The launch rollback seed carried across the quiet start call to the first driver head. *)
Lemma launch_seed_head {F}(x y head:state 64 F) child rec tx log address:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
evaluate(start_call,x)=(None,y) ->state_frame head=state_frame y ->
launch_rollback_seed x tx log address ->launch_rollback_seed head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj & Cl & Cc & _ & _).
pose proof(launch_start_low x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm & _ & _ & Dom & _).
assert(Sy:launch_rollback_seed y tx log address).
{ apply(seed_low x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(seed_low y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal (@globals 64 F) Fr)).
- exact(f_equal (@memaddrs 64 F) Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal (@memory 64 F) Fr)).
Qed.
End Qz198f.

Module Qz1990.
Import Qz47c.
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
Import Qz1928.
Import Qz1935 Qz1966 FlooredDriverReturn Qz198b Qz1988 Qz280 Qz47d Qz47e Qzd6c Qz1934 Qz198f Qz1963 Qzd8c Qzeb1 Qzd77.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition beacon_live(x:state 64 F):=floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition beacon_returned(x:state 64 F):=beacon_live x \/
exists ep fin,mapped ep /\beacon_live ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame x=state_frame fin.

Lemma beacon_live_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_live x ->beacon_live y.
Proof. exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma beacon_returned_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_returned x ->beacon_returned y.
Proof.
intros E [L|(ep & fin & M & P & Run & Same)];[left;exact(beacon_live_frame x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma beacon_live_init(head:state 64 F) owns:
message_tables_owning head bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
sourceBase<=w2n bs ->launch_rollback_seed head tx log address ->beacon_live head.
Proof.
intros T Cover Low Seed.
pose proof(narrow_message_tables head bs tx msg fence first owns _ Cover T)as Tables.
destruct(seed_rollback_live_w head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low (N.le_refl _) Seed)
as(hp & os & fs & ws & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
exists nil;split;[|apply pointer_floor_nil].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma beacon_live_dispatch(a out:state 64 F):
mapped a ->evaluate(frame_dispatch_call,a)=(None,out) ->beacon_live a ->
(~rollback_priced_dispatch a ->beacon_live out) ->beacon_live out.
Proof.
intros M Body La Other.
destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
- exact(floored_stack_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo
Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.


End BeaconLive.
End Qz1990.

Module Qz1991.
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

Import Qz193c Qz1990 Qz1937 Qz1935 Qz1417 Qz1988.
Theorem beacon_priced_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_opcode op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call (hp & os & fs & ws & H & A & Max & _) (ev & rec & Fr & Small & Gap & Stack) Live Other.
apply(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(priced_stack_opcode op))as[Price|No];[|exact(Other Miss No)].
assert(Check:counter_route(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(counter_route(n2w(w2n op))=true);apply counter_route_tail.
destruct Tail as[Swap|[Data|[([|] & E)|([|] & E)]]];unfold jump_byte,extended_swap_byte in *;lia. }
destruct(priced_dispatch_footprint s t ev rec hp op (or_introl Price) Fetch M Fr Small Gap Stack H Max Call)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
pose proof(dispatch_counter_frame s t (w2w op) M Fetch Check Call)as J.
apply(floored_live_heap s t hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End Qz1991.

Module Qz1992.
Import Qzd9f.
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

Import Qz193c Qz1990 Qz1937 Qz1935 Qz1417 Qz1988.

Import Qz1925 Qz1924 Qz962 Qz1410 Qz1918 Qz1919 Qzef1 Qzc4 Qz1991.

(* A short operand prefix can only pop words or mask an address. *)
Lemma operand_counter_check f cost:
operand_binding_price f=Some cost ->
forallb(fun k=>preserves_key k 7 f)Qz193c.rollback_counter_keys=true.
Proof.
unfold operand_binding_price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.

Theorem beacon_reject_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_at s op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(beacon_priced_live s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(priced_stack_at s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev & rec & Fr & Low & Gap & St).
apply(floored_dispatch_call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After s t (w2w op) ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other & Active & Short)].
- assert(Same:state_frame z=state_frame s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & message & flag & Static)].
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner message flag r Byte eq_refl (proj1 M) Static Run Good)). }
split;[exact(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(startup_stack(state_frame z)ev rec);now rewrite Same.
- unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>swap_catalog_state s x ev rec /\
forall k,List.In k Qz193c.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(short_operand_dispatch ev rec Q (fun x H=>proj1(proj1 H)) _ _ en z (w2w op) r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl)) Run Good).
- intros x y E (C & K);split;[exact(swap_catalog_data s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & K) Entry Body End;split.
+ exact(operand_catalog_invocation s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ intros k In;destruct Entry as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound k 7 f(proj1(forallb_forall _ _)(operand_counter_check f cost Price)k In)
vs p ls rt L(set_locals ls(dec_clock x)) y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack & Keys & Words) & Journal);split;[|exact Stack].
apply(floored_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After en z dispatcher r (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live) Run);
[|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Qz1992.

Module Qz1993.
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
Import Qz1928.
Import Qzf58.
Definition finish_origin {F}(s a b:state 64 F):=exists pre,
driver_prefix s pre /\enters_loop frame_guard pre=true /\state_frame a=state_frame(dec_clock pre) /\
clock b<=clock pre /\ clock a<=clock pre.

Theorem prefix_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,driver_prefix s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.

(* G survives every iteration. P tracks the running frame and R accepts
   either a running frame or the root epilogue's terminal state. *)
Theorem synchronized_driver_return {F}(s t:state 64 F)rv lower (G P R:state 64 F->Prop):
let L:=fun u=>(G u /\driver_stack_placed u) /\P u in
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,state_frame y=state_frame x ->R x ->R y) ->(forall x,P x ->R x) ->
mapped s ->L s ->(forall x y,state_frame y=state_frame x ->G x ->G y) ->
(forall x,G x ->exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->finish_origin s a b ->L a ->(G b /\R b) /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->P b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t /\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y)
by(intros x y E (A & B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E ((A & ev & rec & Fr & Low & Gap & Stack) & B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(prefix_continuing_invariant L (fun x=>G x /\R x) s t rv lower Lf EndFrame Start (conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j (pre & Prefix & On0 & ->) At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(iteration_launch_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time (ex_intro _ pre(conj Prefix(conj On0(conj Frame (conj (N.le_trans _ _ _ ClockBound (N.le_sub_l _ _)) MidClock))))) (Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga & ev & rec & Fr & Low & Gap & St) & _). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(priced_dispatch_footprint a out ev rec hp op Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qz1993.

Module Qz1994.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz47d Qzf54 Qz47e Qz203 Qz474 Qz47b Qz47c Qz2de Qzf4f Qzc4 Qz280 Qz22 Qz206 Qzb Qz12c Qz1573 Qzd8c Qzdfe Qzd80 Qzd77 Qz13fc Qzecc Qz1567 Qz1a0 Qz258 ProtectedGlobal Qz257 Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma framed_root_finish_evaluation {F}(mid fin:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid) ->
eval mid kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,state_frame ep=state_frame mid /\evaluate(root_finish,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep kind_test=Some(ValWord(n2w 1)))
by(change(eval(state_frame ep)kind_test=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold choose_child in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End Qz1994.

Module Qz1995.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzdfe Qzdfd Qzd8c Qzd80 Qzecc Qz156d Qzd7f Qzd77 Qz13fc Qz1567 Qz1e.
Open Scope N_scope.

Import Qz1573 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951 Qz1952 Qz1957.

(* Pair (account + storage index) version of OwnedCatalogHeapFrame. *)

Theorem owned_catalog_heap_frame_before_pair {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index IndexS.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End Qz1995.

Module Qz1996.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1576 Qzd7f Qz1564 Qz1567 Qzd80 Qzd8c Qze02 Qzecc Qza12 Qzd75 Qz145a Qzd7b Qzd79 Qzd78 Qz89e Qzc45 Qz84d Qz848 Qzd77 Qza01 Qz12c Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1577 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951 Qz1952 Qz1957 Qz1995.

(* Pair (account + storage index) version of OwnedCatalogMessageRecordSet. *)

Theorem owned_catalog_message_record_set_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct block.
- exact(owned_message_record_set s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(owned_message_record_set s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(withdrawal_catalog_owned_record_set_before_pair s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End Qz1996.

Module Qz1997.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1577 Qz1564 Qzd77 Qz1567 Qzd80 Qzd8c Qza12 Qz9a8 Qz9a9 Qzd7b Qzd79 Qzd78 Qz89e Qzc45 Qz848 Qz84d Qza01 Qz12c Qzb Qza0 Qz1bd Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1578 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951 Qz1952 Qz1957 Qz1995 Qz1996.

(* Pair (account + storage index) version of OwnedCatalogMessageMarks. *)

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.


Definition query_owned (addr:word 64):=
w2n addr+20<=dimword 64 /\forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a.



Definition catalog_message_before_pair ceiling(s:state 64 F):=
message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_before_pair s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma catalog_message_before_at_frame_pair ceiling(s t:state 64 F):
state_frame t=state_frame s ->catalog_message_before_pair ceiling s ->catalog_message_before_pair ceiling t.
Proof.
intros Frame (Tables & C);split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(withdrawal_catalog_before_same_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.




Theorem owned_catalog_mark_transaction_before_pair ceiling(s t:state 64 F) addr:
mapped s ->catalog_message_before_pair ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->catalog_message_before_pair ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame_pair ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before_pair ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame_pair ceiling fin t Exit(conj Warm Final)).
Qed.


Theorem owned_catalog_mark_block_before_pair ceiling(s t:state 64 F) addr ret:
mapped s ->catalog_message_before_pair ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->catalog_message_before_pair ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame_pair ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before_pair ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame_pair ceiling fin t Exit(conj Warm Final)).
Qed.


End CatalogMessageMarks.
End Qz1997.

Module Qz1998.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1567 Qz1566 Qz1564 Qz14fe Qz14fd Qz14d4 Qz1508 Qz1532 Qz14ff Qz13fc Qzecc Qz1506 Qz145a Qzd8c Qzd80 Qzd7f Qzd77 Qza12 Qzd75 Qza0c Qz819 Qz1a0 Qzd7b Qzd79 Qzd78 Qz89e Qzc45 Qz84d Qz848 Qzb Qz12c Qzf Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.

Import Qz1571 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951 Qz1952 Qz1957 Qz1995 Qz1997.

(* Pair (account + storage index) version of CatalogMessageOutputFrame. *)

Theorem catalog_outside_message_region_frame_pair {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns (packet protected:word64) (size bytes:N):
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Ptr Top Domain Byte DirectoryName IndexName IndexNameS Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct Tables as(h & os & fs & ws & Hw & _ & _ & BsEnd & TxEnd & LowMsg & HighMsg & FirstEnd & _ & _ & B & X & _ & All & _).
unfold heap_ptr_at in Hw;rewrite Ptr in Hw;injection Hw as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Full:instance_group s hp owns(os++fs)).
{ apply(same_table_members s hp owns ((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg (Lo & End).
destruct(proj1 Full r Mem)as((FloorT & Width & Stride & Contents) & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_ & _ & Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:table_bindings_frame s t bs 80).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:table_bindings_frame s t tx 72).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
destruct(table_groups_data_frame s t hp hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf) old fresh
Bo Tx Group (N.le_refl _) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H);pose proof(proj1(proj1 Reads) b len D).
apply Keep;[lia|left;lia]. }
destruct(proj1 Ix hp old fresh Ptr Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
destruct(proj1(proj2 Ix) hp old fresh Ptr Bo Tx Group)as(sitem & SIndex & SWidth & SOrder & SReady & SApart & SScratch & SSeparated).
assert(IndexReady:instance_ready t hp item).
{ pose proof Ready as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2(proj1 Reads) item Index Ready b len S).
apply Keep;[lia|left;lia]. }
assert(SIndexReady:instance_ready t hp sitem).
{ pose proof SReady as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes sitem) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2 Reads sitem SIndex SReady b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl) DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ refine(conj _(conj _ _));[intros top post fresh' H' B' T' G'..|].
3:{ exact(apart_kept s t item sitem hp hp hp hp(proj2(proj2 Ix))Index Ready SIndex SReady IndexName IndexNameS IndexReady SIndexReady). }
all:unfold heap_ptr_at in H';unfold heap_ptr_at in Top;
rewrite Top in H';injection H' as <-;
destruct(record_groups_agree t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
* exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
* exists sitem;split;[now rewrite IndexNameS|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+ split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(catalog_reads_before_frame_pair s t hp hp directory parts parts records zones (w2n fence) item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex IndexNameS SReady SIndexReady).
Qed.
End Qz1998.

Module Qz1999.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzdfe Qzdfd Qzd8c Qzd80 Qzecc Qz156d Qzd7f Qzd77 Qz13fc Qz1567 Qz1e.
Open Scope N_scope.

Import Qz1573 Qz1949 Qz1995 Qz1997 Qz1998.
Theorem owned_catalog_heap_frame_pair {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(owned_catalog_heap_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first (w2n fence) owns).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1567 Qz1566 Qz1564 Qz14fe Qz14fd Qz14d4 Qz1508 Qz1532 Qz14ff Qz13fc Qzecc Qz1506 Qz145a Qzd8c Qzd80 Qzd7f Qzd77 Qza12 Qzd75 Qza0c Qz819 Qz1a0 Qzd7b Qzd79 Qzd78 Qz89e Qzc45 Qz84d Qz848 Qzb Qz12c Qzf Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.

Import Qz1571 Qz1949 Qz1995 Qz1997 Qz1998.
Theorem catalog_outside_message_frame_pair {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Storage Keep.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Low & High & _).
exact(catalog_outside_message_region_frame_pair s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176 (w2n first-w2n fence) Cover M Tables C Ptr Top D B Names Index Storage
ltac:(apply Cover;right;auto) Low Low ltac:(lia) Keep).
Qed.
End Qz1999.

Module Qz199a.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qzdff Qzf20 Qz1568 Qzd81 Qzc45 Qz1bd Qz12c Qza0c Qza12 Qzc42 Qz1a0 Qz14fe Qz1566 Qz1509 Qz13fc Qz1e.
Open Scope N_scope.

Section Preservation.
Context {F}(s t:state 64 F)(Mem:memory t=memory s)(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Lemma preserved_bound_rows base specs rows:
List.Forall2(represents_block_row s base)specs rows ->List.Forall2(represents_block_row t base)specs rows.
Proof.
intros R;induction R;constructor;[|assumption].
unfold represents_block_row,leaf_table_slot,gas_cell in *;now rewrite Dom,Mem.
Qed.
Lemma preserved_insert_row hp r:instance_ready s hp r ->instance_ready t hp r.
Proof.
intros(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma preserved_reusable_rows hp owns rows:reusable_instance_group s hp owns rows ->reusable_instance_group t hp owns rows.
Proof.
intro Rows;apply(runtime_group_data_frame s t hp hp owns rows Rows(N.le_refl _)Dom Byte);intros;now rewrite Mem.
Qed.

Theorem runtime_catalog_unchanged_data bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->
(forall k,List.In k [strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t) k=FLOOKUP(globals s)k) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M Keys (h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds)
(hp & parts & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads).
assert(PtrKeep:forall p,heap_ptr_at s p ->heap_ptr_at t p).
{ intros p P;unfold heap_ptr_at;rewrite Keys;[exact P|cbn;auto]. }
assert(Index:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;right;right;right;right;left;reflexivity).
split.
- exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply preserved_bound_rows;assumption|apply preserved_reusable_rows;assumption|rewrite Keys;[assumption|cbn;auto]].
- exists hp,parts,records,zones,old,fresh,index;do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply preserved_bound_rows;assumption|apply preserved_reusable_rows;assumption|apply preserved_insert_row;assumption|rewrite Index;assumption].
+ refine(catalog_reads_before_frame s t hp hp dir parts parts records zones ceiling index Dir Reads _ Name Index Ready (preserved_insert_row _ _ Ready)).
intros;now rewrite Mem.
+ refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte (PtrKeep hp Ptr)(N.le_refl _)(or_introl eq_refl) _ _).
* apply Keys;right;right;right;left;reflexivity.
* intros;now rewrite Mem.
+ intros r I Case;apply preserved_insert_row,Strong;[exact I|].
unfold gas_cell in Case |- *;now rewrite Mem in Case.
Qed.
End Preservation.
End Qz199a.

Module Qz199b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz47d Qzf54 Qz47e Qz203 Qz474 Qz47b Qz47c Qz2de Qzf4f Qzc4 Qz280 Qz22 Qz206 Qzb Qz12c Qz1573 Qzd8c Qzdfe Qzd80 Qzd77 Qz13fc Qzecc Qz1567 Qz1a0 Qz258 ProtectedGlobal Qz257 Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1994 Qz199a Qzf20 Qz1568.
Theorem reusable_root_finish {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
has_word s(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qz47d.epilogue_call,s)=(None,ep) ->state_frame ep=state_frame s) ->
eval s kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling /\memory t=memory s.
Proof.
intros M Tables Cat Done Epi Kind Run.
destruct(framed_root_finish_evaluation s t Done Epi Kind Run)as(ep & Frame & Finish).
assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite Frame).
assert(Mem:memory t=memory s)by(exact(eq_trans(root_restore_memory _ _ Finish)(f_equal (@memory 64 F)Frame))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite <-(f_equal(fun st=>FLOOKUP(globals st)k) Frame:FLOOKUP(globals ep)k=FLOOKUP(globals s)k).
refine(run_keeps_key k(fun _=>false)_ (root_finish,ep)(proj1 Me) K _ _ Finish).
apply forallb_forall;intros item _;reflexivity. }
assert(Names:forall k,List.In k [strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply Keys;reflexivity. }
destruct(runtime_catalog_unchanged_data s t Mem Dom Byte bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns M Names Tables Cat)as(T & C).
exact(conj T(conj C Mem)).
Qed.
End Qz199b.

Module Qz199c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz15a4 Qzdde Qz45e Qze13 Qza14.
Import Qz15a5 Qz136 Qz15a1 Qzd9f Qze16 Qz3ba Qz9b.
Import Qz15a6 Qz30c Qz15be Qz15af Qzcf0 Qz1580 Qz1493 Qz15ab.
Import Qz15cd Qz15ce Qzecc Qz200 Qz206.
Import Qz1568 Qzf20.
Import Qz15cf Qz199b Qz474 Qzc4.
Definition simple_root_finish {F}(s:state 64 F):=
eval s kind_test=Some(ValWord(n2w 1)) /\(eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) \/
exists saved,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
End Qz199c.

Module Qz199d.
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
Import Qz13fd Qzeef Qz4d4 Qzf0e Qz256 Qzef0 ProtectedGlobal Qz2d0.
Import Qz13fe Qz1999 Qz1997 Qz1532.
Import Qz13fc Qzd77 Qz136.
Example stack_helpers_keep_storage_index:
forallb(preserves_key(builder_index_name true)7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stack_phrase_keeps_storage_index {F} stmt(s t:state 64 F)fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true).
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
assert(Frame:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ Prior;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(checked_effects_sound stmt s P Frame _ (checked_function_invocation stmt s P Frame stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
intros site f args Check Here x p ls rt o z At Prior Enter Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound (builder_index_name true) 7 f
((proj1(forallb_forall _ _))stack_helpers_keep_storage_index f(effect_member f Check))
vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Prior).
Qed.

Section PairedStack.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.






End PairedStack.
End Qz199d.

Module Qz199e.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qz96 Qz9c Qz9d Qz22 Qz2c1 Qzd16 Qzb Qzd09 Qza07 Qz9b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzc7 Qzd17 Qzd35 Qz1e Qzf Qza1.
Definition ancestor_separated_cell (p:prog 64):=forall F(s t:state 64 F) bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")offset ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma ancestor_separated_store off e:off<72 ->
(forall F(s:state 64 F)offset,has_word s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
ancestor_separated_cell(panLang.Store(ancestor_addr off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(ancestor_addr off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[ancestor_addr eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(store_keeps_bindings _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));exact(Room off Bound).
Qed.
Lemma ancestor_separated_if g p q:ancestor_separated_cell p ->ancestor_separated_cell q ->ancestor_separated_cell(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma ancestor_separated_seq p q:ancestor_separated_cell p ->ancestor_separated_cell q ->ancestor_separated_cell(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B) ltac:(unfold has_word;rewrite L;exact O) Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.

Lemma ancestor_separated_prefix:ancestor_separated_cell ancestor_prefix.
Proof.
apply ancestor_separated_if;[apply ancestor_separated_seq|apply ancestor_separated_if].
- apply(ancestor_separated_store 56);[reflexivity|intros;eexists;reflexivity].
- apply(ancestor_separated_store 64);[reflexivity|intros;eexists;eassumption].
- apply(ancestor_separated_store 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma ancestor_separated_return {F}(s t:state 64 F) bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")off ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(returning_sequence ancestor_prefix (panLang.Return(panLang.Const(n2w 0))) s t v eq_refl Run)as(u & Stores & Tail).
destruct(ancestor_separated_prefix _ s u bs off a B O Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.

Lemma history_ancestor_earlier {F}(s t:state 64 F)bs target:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n target<w2n bs ->w2n bs+72<=dimword 64 ->evaluate(history_ancestor_call,s)=(None,t) ->memory t target=memory s target.
Proof.
intros M B Low High Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(memory z target=memory s target);refine(proj2(ancestor_separated_return en z bs (n2w 1) target val B _ _ Body)).
- unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qz199e.

Module Qz199f.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz197 Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz6a7 Qz3c6 Qzce7 Qzc00 Qz8b.
Definition input_table_cell (pl arr:word 64)(n:N)(a:word 64):Prop:=
a=(pl+n2w 32)%w \/a=(pl+n2w 40)%w \/exists j,j<n /\(a=(arr+n2w(16*j))%w \/a=tx_length_cell arr j).
Definition input_table_frame (pl arr:word 64)(n:N) (m:word_heap):heap_assertion.
Proof.
refine {|cells:=input_table_cell pl arr n;holds:=fun h=>forall a,input_table_cell pl arr n a ->h a=m a|}.
intros x y Same H a Cell;rewrite Same by exact Cell;exact(H a Cell).
Defined.
Lemma input_table_owned_before pl arr (bs:word 64) n:
w2n pl+136<=w2n bs ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n bs ->
forall m,owned_below(input_table_frame pl arr n m)bs.
Proof.
intros P A B m a [->|[->|(j & J & [->| ->])]];unfold tx_length_cell;rewrite frame_slot_offset;pose proof(w2n_lt bs);lia.
Qed.
Lemma input_table_frame_endpoints {F}(s t:state 64 F) pl arr n (bs:word 64):
memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<1073741824 ->
decoded_tx_spans s pl bs ->holds(input_table_frame pl arr n (memory s))(memory t) ->
memory t(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans t pl bs.
Proof.
intros A N Bound (Room & rows & count & R & C & Small & After & Size & Values) Keep.
rewrite A in R;injection R as <-;rewrite N in C;injection C as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst count.
assert(Cells:forall a,input_table_cell pl arr n a ->memory t a=memory s a)by exact Keep.
assert(T:memory t(pl+n2w 40)%w=Word(n2w n))by(rewrite Cells;[exact N|right;left;reflexivity]).
split;[exact T|split;[exact Room|exists arr,n]].
split;[rewrite Cells;[exact A|left;reflexivity]|split;[exact T|split;[exact Bound|split;[exact After|split;[exact Size|]]]]].
intros j J;destruct(Values j J)as(ptr & len & P & L & Range);exists ptr,len.
split;[rewrite Cells;[exact P|right;right;exists j;auto]|split;[rewrite Cells;[exact L|right;right;exists j;auto]|exact Range]].
Qed.
End Qz199f.

Module Qz19a0.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Import Qz50f Qzd14 Qz9ca Qzd35 Qz199e Qzcfb Qz9ab Qz1dd Qzc81 Qz1e3 Qz3d0.
Definition after_history_route:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route after_history_route (path_mark[declaration_tail;declaration_tail]block_tx_spine) after_history after_ancestor.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem after_history_transaction_spans {F}(start s t:state 64 F) pl bs n lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start after_history s ->follows_route after_history_route after_history s after_ancestor t ->lower<=clock t ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n sponge_frontier<=w2n pl ->
allocated_through(w2n bs+72)(globals s) ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
memory s(pl+n2w 40)%w=Word(n2w n) ->decoded_tx_spans s pl bs ->
has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans t pl bs /\allocated_through(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front (hp & Ptr & Low & High) Pl Ntx Count Rows.
pose proof(route_reaches _ _ _ _ _ Path)as To.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & _ & <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as <-.
assert(Fresh:evaluate(Qz9ab.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(history_ancestor_call,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
destruct(fresh_call_block_frame start s b lower M B Hit Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Fresh)as(base & Hp & Ts & Stable & _ & _ & Keep).
unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as <-.
pose proof(mapped_preserved _ _ _ _ Fresh (path_mapped _ _ _ _ M Visit))as Mb.
assert(Cells:forall a,w2n pl<=w2n a ->w2n a+8<=w2n bs ->memory c a=memory s a).
{ intros a A End;rewrite(history_ancestor_earlier b c bs a Mb (eq_trans Stable Block) ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) Anc).
apply Keep;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia]. }
assert(Loc:locals c=locals s).
{ destruct(ordinary_call_exit _ _ _ _ _ Anc Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->).
change(locals b=locals s);destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity. }
split;[unfold has_word;rewrite Loc;exact Pl|split;[unfold has_word;rewrite Loc;exact Ntx|split]].
- rewrite Cells;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia].
- split;[apply(transport_decoded_spans s c pl bs bs Rows (N.le_refl _));exact Cells|].
destruct(fresh_record_geometry start s b M B Hit Fresh)as(base & stop & _ & _ & Ts' & End & _ & Fit & _).
rewrite Ts in Ts';injection Ts' as <-.
exists stop;split;[|lia].
destruct(ordinary_call_exit _ _ _ _ _ Anc Logic.I)as(vs & body & ls & rt & rv & mid & _ & Look & Run & _ & ->).
rewrite(proj1 Mb)in Look;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop)).
rewrite(Qz258.preserves_key_sound (strlit "heap_ptr") 3 (strlit "track_ancestor_access") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);exact End.
Qed.
End Qz19a0.

Module Qz19a1.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Import Qzd14 Qz9ca Qzd35 Qz199e Qz9ab Qz1dd Qzc81 Qz1e3 Qz3d0.
Import Qzff3 Qzcf9 Qzcf0 Qzcfa Qzcfb Qz50f.
Definition system_return_site (p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "lasth")
|Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _) _))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access")
|_=>false end.
Theorem system_continuation_floor {F}(start t:state 64 F) lower site:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(site=after_beacon \/site=after_history) ->reached Qz15.entry_call start site t ->lower<=clock t ->
exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\heap_ptr_at t hp /\w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros M B U P [->| ->] Site Cut;
eapply(block_record_at_observer system_return_site _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End Qz19a1.

Module Qz19a2.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Import Qz50f Qzd14 Qz9ca Qzd35 Qz199e Qzcfb Qz9ab Qz1dd Qzc81 Qz1e3 Qz3d0.
Import Qz19a1 Qzff3 Qz1847 Qz199f Qz184e Qz19a0 Qzcf9 Qzcf0 Qzcfa Qzd60 Qzcef.
Definition system_input_rows {F}(s:state 64 F) pl bs n:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans s pl bs.
Definition system_call_input_frame {F}(start:state 64 F) lower:=forall call (s t:state 64 F) pl bs n arr,
(call=beacon_call \/ call=history_call) ->reached Qz15.entry_call start call s ->
evaluate(call,s)=(None,t) ->lower<=clock t ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->system_input_rows s pl bs n ->
memory s(pl+n2w 32)%w=Word arr ->owned_below(input_table_frame pl arr n(memory s))bs ->
holds(input_table_frame pl arr n(memory s))(memory t).

Local Lemma return_system_rows {F}(start:state 64 F) lower call s t pl bs n:
mapped start ->system_call_input_frame start lower ->(call=beacon_call \/call=history_call) ->
reached Qz15.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->
system_input_rows s pl bs n ->allocated_through(w2n bs+72)(globals t) ->system_input_rows t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block & Floor & Count & Rows).
pose proof Rows as(Room & arr & cnt & A & C & Small & After & Size & Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A (input_table_owned_before pl arr bs n Room After Size (memory s)))as Keep.
destruct(input_table_frame_endpoints s t pl arr n bs A Count Bound Rows Keep)as(Ct & Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(run_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run);exact Block end.
Qed.
Definition system_pair_route:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route system_pair_route (path_mark[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]block_tx_spine) beacon_call_site after_history.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma table_stops_before_buf {F}(s:state 64 F) rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi & _ & Gap & _ & T);specialize(IH hi T);lia]. Qed.
Theorem initialized_history_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock site ->
reached Qz15.entry_call start after_history site ->system_call_input_frame start lower ->
exists pl bs n,has_word site(strlit "pl")pl /\has_word site(strlit "ntx")(n2w n) /\w2n sponge_frontier<=w2n pl /\n<1073741824 /\system_input_rows site pl bs n.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof system_pair_route_checked as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms;pose proof(route_reaches _ _ _ _ _ Path)as To.
destruct(initialized_beacon_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Visit)
as(pl & bs & bo & n & Block & Nibble & Front & Pl & Ntx & Count & Small & Bo & Before & Fit & Rows & lo & buf & stop & Lo & Stop & _ & End & _ & Tables).
pose proof(table_stops_before_buf s _ _ lo Tables)as Below.
assert(Layout:system_input_rows s pl bs n)by(split;[exact Block|split;[exists stop;split;[exact Stop|lia]|exact(conj Count Rows)]]).
pose proof(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1 Ms) Path)as PlT.
pose proof(lexical_slot _ _ _ _ (strlit "ntx") _ _ U eq_refl (proj1 Ms) Path)as NT.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & q4 & t & [= <-] & E4 & _ & <-).
assert(First:evaluate(beacon_call,s)=(None,a))by(inversion E1;subst;assumption).
assert(Last:evaluate(history_call,c)=(None,t))by(inversion E4;subst;assumption).
assert(AtC:reached Qz15.entry_call start history_call_site c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached after_beacon a after_history t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached Qz15.entry_call start after_beacon a)by(eapply reached_child;[exact Visit|exact E1]).
assert(Acut:lower<=clock a)by(pose proof(path_clock_bound _ _ _ _ Rest);lia).
destruct(system_continuation_floor start a lower after_beacon M (declaration_base _ _ _ D) Prior Saved (or_introl eq_refl) Aroot Acut)as(ba & ha & B1 & H1 & L1).
destruct(system_continuation_floor start t lower after_history M (declaration_base _ _ _ D) Prior Saved (or_intror eq_refl) Root Cut)as(bt & ht & B2 & H2 & L2).
assert(Ba0:FLOOKUP(globals a)(strlit "bo")=Some(ValWord bo)).
{ rewrite(run_keeps_key _ _ (proj1 block_output_name_checked)(beacon_call,s)(proj1 Ms) eq_refl _ _ First);exact Bo. }
rewrite Ba0 in B1;injection B1 as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) beacon_call_site _ _ _ (proj1 Ms) eq_refl To)),Bo in B2;injection B2 as <-.
destruct(return_system_rows start lower beacon_call s a pl bs n M Calls (or_introl eq_refl) (reached_child _ _ _ _ _ _ Visit (seq_left_run _ _ _)) First ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia) Pl Ntx Front Nibble Small Layout ltac:(exists ha;split;[exact H1|lia]))as(Ba & Fa & Ca & Ra).
assert(Test:evaluate(choose_history_hash,b)=(None,c))by(inversion E3;subst;assumption).
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit E1) E2))as Mb.
pose proof(read_only_sound _ no_reads_sound _ (proj2(proj2 history_prefix_shape)) b c _ (proj1 Mb) Test)as Same.
assert(Mem:memory c=memory a)by(inversion E2;subst;exact(f_equal fst Same)).
assert(G:globals c=globals a)by(inversion E2;subst;exact(f_equal snd Same)).
assert(Rc:system_input_rows c pl bs n).
{ split;[rewrite G;exact Ba|split;[rewrite G;exact Fa|split;[rewrite Mem;exact Ca|]]].
apply(transport_decoded_spans a c pl bs bs Ra (N.le_refl _));intros;rewrite Mem;reflexivity. }
assert(Loc:locals t=locals c)by(destruct(ordinary_call_exit _ _ _ _ _ Last Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,bs,n;split;[unfold has_word;rewrite PlT;exact Pl|split;[unfold has_word;rewrite NT;exact Ntx|split;[exact Front|split;[exact Small|]]]].
eapply(return_system_rows start lower history_call c t pl bs n M Calls (or_intror eq_refl));[eapply reached_child;[exact AtC|apply seq_left_run]|exact Last|exact Cut|unfold has_word;rewrite <-Loc,PlT;exact Pl|unfold has_word;rewrite <-Loc,NT;exact Ntx|exact Front|exact Nibble|exact Small|exact Rc|exists ht;split;[exact H2|lia]].
Qed.
End Qz19a2.

Module Qz19a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz70 Qz34e Qzc94 Qzc8e Qzc95 Qzc9c Qz76 Qz1e3.
Definition iteration_input_bounded {F}(s:state 64 F) :=
exists arr n j pl (base:word 64),
has_word s(strlit "ptxs")arr /\has_word s(strlit "i")(n2w j) /\j<n /\
descriptors_below_payload s arr n pl /\guest_arenas s /\heap_ptr_at s base /\w2n pl<=w2n base.
Definition iterator_table {F}(s:state 64 F) arr n pl:=
descriptors_below_payload s arr n pl /\exists hp,heap_ptr_at s hp /\guest_arenas s /\w2n pl<=w2n hp /\w2n arr+16*n<=w2n hp.
End Qz19a3.

Module Qz19a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz70 Qz34e Qzc94 Qzc8e Qzc95 Qzc9c Qz76 Qz1e3.
Import Qzc93 Qz351 Qz45e.
Definition payload_pointer_decl:=Dec(strlit "ptxs") One (panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))index_site.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]block_tx_spine payload_pointer_decl (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma declared_state {F} k sh e q (s u:state 64 F):
child_run (Dec k sh e q)s q u ->exists v,eval s e=Some v /\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem initial_transaction_pointer {F}(start init:state 64 F):
mapped start ->reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists s,reached Qz15.entry_call start payload_pointer_decl s /\memory init=memory s /\globals init=globals s /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals s)(strlit "ntx") /\
forall pl arr,has_word s(strlit "pl")pl ->gas_cell s pl 32=Word arr ->has_word init(strlit "ptxs")arr.
Proof.
intros M R;destruct(recover_route _ _ _ _ _ _ transaction_pointer_path (proj1 M) R)
as(s & At & p & mid & [= <-] & First & q & last & [= <-] & Second & _ & <-).
destruct(declared_state _ _ _ _ s mid First)as(v & Read & ->).
destruct(declared_state _ _ _ _ _ last Second)as(i & _ & ->).
exists s;split;[exact At|split;[reflexivity|split;[reflexivity|split]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros pl arr P Cell.
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w)).
{ cbn[eval loc extra.OPT_MMAP];rewrite P;reflexivity. }
pose proof(successful_descriptor_load s _ _ _ _ Addr Cell Read)as ->.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qz19a3.
End Qz19a4.

Module Qz19a5.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Import Qz50f Qzd14 Qz9ca Qzd35 Qz199e Qzcfb Qz9ab Qz1dd Qzc81 Qz1e3 Qz3d0.
Import Qz199f Qz184e Qz19a0 Qzcf9 Qzcf0 Qzcfa Qzd60 Qzcef.
Import Qz19a2 Qz19a3 Qz19a4.
Definition transaction_pointer_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma transaction_pointer_arenas {F}(start t:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start payload_pointer_decl t ->lower<=clock t ->guest_arenas t.
Proof.
intros M B U P Visit Cut;eapply(paired_source_arena transaction_pointer_mark start t payload_pointer_decl lower);try eassumption;try reflexivity.
Qed.
Definition installed_input_array {F}(start:state 64 F) arr n pl:=exists t (bs:word 64),
reached Qz15.entry_call start payload_pointer_decl t /\has_word t(strlit "pl")pl /\
has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr /\n<1073741824 /\
w2n sponge_frontier<=w2n pl /\w2n pl+136<=w2n bs /\w2n arr+16*n<=w2n bs /\decoded_tx_spans t pl bs.
End Qz19a5.

Module Qz19a6.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz197 Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz1847 Qzc81 Qz257.
Import Qz1dd Qz16e6 Qzd59 Qz1845 Qzd44 Qz1849 Qz1848 Qz19a5 Qz19a4.
Local Lemma execute_si_digit_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start execute_suffix t ->has_word t(strlit "si")si ->digit_workspace_before start si.
Proof.
intros D start Root S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=guest_table)by exact(path_code _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

unfold has_word in S;rewrite SiT in S.
destruct(recover_route _ _ _ _ _ _ (proj1 count_validation_path) C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(validation_call,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(validation_input_digit_order input ctxt s0 k v si D At S).
Qed.
Theorem output_payload_after_digit_workspace input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & _ & Gap & Obj & _).
destruct(ProofBatch0075.Qz184a.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup)(proj1 M) Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:has_word c(strlit "si")si)by(unfold has_word in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_digit_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End Qz19a6.

Module Qz19a7.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz197 Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz1847 Qzc81 Qz257.
Import Qz1dd Qz16e6 Qzd59 Qz1845 Qzd44 Qz1849 Qz1848 Qz19a5 Qz19a4.
Import Qz953 Qz50f Qz184b Qz19a6.
Fixpoint preserved_slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>keeps_local key a &&preserved_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&preserved_slot_route key rest b
|_,_=>false end.
Theorem preserved_lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
preserved_slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(keeps_local_sound _ (_,_) Safe);[eassumption|left;reflexivity].
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.

Definition output_to_input_table:=spine_route transaction_pointer_mark output_init.
Local Example pointer_after_output:unique_route output_to_input_table transaction_pointer_mark output_init payload_pointer_decl /\preserved_slot_route(strlit "pl")output_to_input_table output_init=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem pointer_after_digit_workspace input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
apply(output_payload_after_digit_workspace input ctxt s0 k lower out pl D U P R);[pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia|].
unfold has_word in Pl|-*;rewrite <- (preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path);exact Pl.
Qed.
Theorem pointer_nibble_before_payload input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->input_nibble_order start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
destruct(initialized_output_spans input ctxt s0 k out lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) R)as(p0 & _ & _ & _ & _ & Nibble & _ & Bind & _).
unfold has_word in Pl,Bind;rewrite(preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path),Bind in Pl;injection Pl as <-;exact Nibble.
Qed.
End Qz19a7.

Module Qz19a8.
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

Import Qz114a Qz131b Qz183e Qz184e Qz30c Qz96 Qz17fa Qz1847.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1838 Qz1852 Qz180e Qz10dc Qzc93 Qzd39.
Import Qz1854 Qz1861 Qz1860 Qz10c4 Qzd60 Qz150d Qz1862.
Import Qz1863 Qz1834.
Import Qz1874 Qzd73 Qzc44 Qz114a Qzd78.
Import Qz19a6 Qz10fb Qz10f5 Qz351 Qz509 Qz2be Qzc97 Qz50f Qz10fa Qzd44.
Import Qz4b6 Qz19a7.
Definition output_to_first:=spine_route beacon_site_mark output_init.
Example beacon_payload_route:unique_route output_to_first beacon_site_mark output_init beacon_call_site /\
preserved_slot_route(strlit "pl")output_to_first output_init=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem beacon_payload_digits input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(output_payload_after_digit_workspace input ctxt s0 k lower out pl D U P Visit).
- pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia.
- unfold has_word in *;rewrite <-Keep;exact Pl.
Qed.
End Qz19a8.

Module Qz19a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz47d Qzf54 Qz47e Qz203 Qz474 Qz47b Qz47c Qz2de Qzf4f Qzc4 Qz280 Qz22 Qz206 Qzb Qz12c Qz1573 Qzd8c Qzdfe Qzd80 Qzd77 Qz13fc Qzecc Qz1567 Qz1a0 Qz258 ProtectedGlobal Qz257 Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1994 Qz1999 Qz1997 Qz1949 Qz2ef Qz1928 Qz199c Qz13fd Qze74 Qz1684 Qz13fa Qz257 Qz47e Qzf54 Qzc4 Qz203 Qz200 Qz206 Qz2c4.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
End Qz19a9.

Module Qz19aa.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzfa Qz165 Qz166 Qz6f Qzeb Qzec Qzb Qzd Qzf Qzc7 Qz136.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1915 Qz483 Qza0 Qzef1 Qzc4 Qz1919 Qz1e2.
Local Abbreviation pop_body:=(function_body guestFn_stack_pop).
Definition pop_work_limit:=Eval vm_compute in match block_bound statement_steps pop_body with Some n=>n|None=>0 end.
Example pop_work_limit_checked:block_bound statement_steps pop_body=Some pop_work_limit.
Proof. reflexivity. Qed.

(* An empty stack stops this binding before the opcode's continuation. *)
Lemma rejecting_pop_binding_work {F} p(s t:state 64 F)r k:
starts_stack_pop p=true ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->source_work statement_steps p s=Some k ->k<=1+pop_work_limit.
Proof.
intros Check C Empty Run W;unfold starts_stack_pop in Check;destruct p;try discriminate Check.
lazymatch type of Run with evaluate(DecCall _ _ _ ?args _,_)=_=>destruct args end;try discriminate Check.
apply bool_decide_spec in Check;subst.
assert(Look:lookup_code guest_table (strlit "stack_pop") (@nil(v 64))=Some(pop_body,(FEMPTY,Comb[One;One;One;One]))).
{ unfold lookup_code;assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(pop_body,Comb[One;One;One;One])))by(vm_compute;reflexivity);rewrite Fn.
match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity. }
rewrite source_work_unfold in W;cbn[work_layer]in W;unfold call_work in W;cbn[extra.OPT_MMAP]in W;rewrite C,Look in W.
destruct(clock s=?0)eqn:Tick in W;[injection W as <-;change(1<=1+pop_work_limit);apply N.le_add_r|].
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(block_bound_sound _ _ _ pop_work_limit_checked en)as(j & J & Bnd);apply source_work_block in J;rewrite J in W.
pose proof(empty_stack_pop_rejects F en C Empty)as Reject.
destruct(evaluate(pop_body,en))as[[out|]z]eqn:E;destruct Reject as[Stop _];[destruct out|];try contradiction Stop;
injection W as <-;change(1+(j+0)<=1+pop_work_limit);lia.
Qed.
End Qz19aa.

Module Qz19ab.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzfa Qz165 Qz166 Qz6f Qzeb Qzec Qzb Qzd Qzf Qzc7 Qz136.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1915 Qz483 Qza0 Qzef1 Qzc4 Qz1919 Qz1e2.
Local Opaque evaluate dispatcher guest_table.
Definition rejection_budget (p:prog 64)(n:N):=forall F(s t:state 64 F)r k,
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->finish_or_error r ->source_work statement_steps p s=Some k ->k<=n.

Lemma rejecting_call_budget f args tail ps b rt n:
FLOOKUP guest_table f=Some(ps,(b,rt)) ->rejects_empty_stack b ->rejection_budget b n ->
let call:=panLang.Call(Some(None,None))f args in
rejection_budget(Seq call tail)(1+statement_steps call+n).
Proof.
intros Fn Reject Budget call F s t r k C Zero Run Good W.
rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn call)in Run,W;unfold call in Run,W;cbn[evaluate_body]in Run,W.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args;[|injection Run as <- <-;contradiction].
destruct(lookup_code(code s)f vs)as[[body[ls sh]]|]eqn:L;[|injection Run as <- <-;contradiction].
assert(Same:body=b)by(exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn L));subst body.
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|].
rewrite fix_clock_evaluate in Run,W.
set(en:=set_locals ls(dec_clock s))in *;pose proof(Reject F en C Zero)as No.
destruct(evaluate(b,en))as[[o|]u]eqn:B;[destruct o|];try solve[injection Run as <- <-;contradiction];try solve[exfalso;exact(proj1 No)].
injection Run as <- <-.
fold call in W;rewrite(source_work_unfold statement_steps call)in W;unfold call in W;cbn[work_layer]in W.
unfold call_work in W;rewrite Args,L,Tick in W.
fold en in W;rewrite B in W.
destruct(source_work_total statement_steps b en)as(j & J);fold en in W;rewrite J in W.
pose proof(Budget F en u _ j C Zero B Good J)as Cap.
change(Some(1+(statement_steps call+(j+0)))=Some k)in W;injection W as <-;change(1+(statement_steps call+(j+0))<=1+statement_steps call+n);lia.
Qed.

Lemma rejecting_decl_budget name sh e body n:
rejection_budget body n ->rejection_budget(Dec name sh e body)(statement_steps(Dec name sh e body)+n).
Proof.
intros Budget F s t r k C Zero Run Good W.
rewrite source_work_unfold in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[v|]eqn:E;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)in Run,W;[|injection Run as <- <-;contradiction].
rewrite <-source_work_unfold in W.
lazymatch type of Run with context[evaluate(body,?st)]=>set(en:=st)in * end.
destruct(evaluate(body,en))as[o u]eqn:B;injection Run as <- <-.
destruct(source_work_total statement_steps body en)as(j & J);rewrite J in W;injection W as <-.
apply N.add_le_mono_l;exact(Budget F en u o j C Zero B Good J).
Qed.

Lemma static_check_price {F}(s:state 64 F)k:code s=guest_table ->
source_work statement_steps static_check s=Some k ->k<=16.
Proof.
intros C W;set(body:=function_body guestFn_require_not_static).
assert(L:lookup_code guest_table(strlit "require_not_static")(@nil(v 64))=Some(body,(FEMPTY,One)))by(apply nullary_lookup;vm_compute;reflexivity).
rewrite source_work_unfold in W;cbn[static_check work_layer]in W;unfold call_work in W;cbn[extra.OPT_MMAP]in W;rewrite C,L in W.
destruct(clock s=?0)eqn:Tick;[injection W as <-;change(1<=16);lia|].
set(en:=set_locals FEMPTY(dec_clock s))in *;destruct(evaluate(body,en))as[[o|]u];[destruct o|];
destruct(block_bound_sound statement_steps body 15 eq_refl en)as(j & J & Cap);apply source_work_block in J;rewrite J in W;injection W as <-;change(1+(j+0)<=16);lia.
Qed.
Lemma rejecting_guard_budget tail n:rejection_budget tail n ->rejection_budget(Seq static_check tail)(17+n).
Proof.
intros Budget F s t r k C Zero Run Good W;rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(source_work_total statement_steps static_check s)as(j & J);rewrite J in W;pose proof(static_check_price s j C J)as Cap.
destruct(evaluate(static_check,s))as[o u]eqn:E;destruct o;[injection W as <-;change(1+j<=17+n);lia|].
destruct(guard_call_frame s u None C E)as(Same & _).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
assert(Zu:eval u(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(state_frame u)(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
destruct(source_work_total statement_steps tail u)as(h & H);rewrite H in W;injection W as <-.
pose proof(Budget F u t r h Cu Zu Run Good H);change(1+(j+h)<=17+n);lia.
Qed.
End Qz19ab.

Module Qz19ac.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzfa Qz165 Qz166 Qz6f Qzeb Qzec Qzb Qzd Qzf Qzc7 Qz136.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1915 Qz483 Qza0 Qzef1 Qzc4 Qz1919 Qz1e2.
Import Qz19aa Qz19ab.

Fixpoint rejection_phrase_quote (fuel:nat)(p:prog 64):option N:=
if starts_stack_pop p then Some(1+pop_work_limit)else match fuel with O=>None|S d=>
match p with
|Dec _ _ _ tail=>option_map (N.add(statement_steps p)) (rejection_phrase_quote d tail)
|Seq(panLang.Call(Some(None,None)) f args as call)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with []=>true|_=>false end)
then option_map(N.add 17)(rejection_phrase_quote d tail)
else match FLOOKUP guest_table f with Some(_,(b,_))=>option_map(N.add(1+statement_steps call))(rejection_phrase_quote d b)|None=>None end
|_=>None end end.
Local Opaque evaluate dispatcher guest_table starts_stack_pop.
Theorem rejection_phrase_quote_sound fuel:forall p price,rejection_phrase_quote fuel p=Some price ->
rejects_empty_stack p /\rejection_budget p price.
Proof.
induction fuel as[|d IH];intros p price;cbn[rejection_phrase_quote];destruct(starts_stack_pop p)eqn:First.
1,3:intros[= <-];split;[exact(starts_pop_rejects p First)|intros F s t r k C Zero Run _ W;exact(rejecting_pop_binding_work p s t r k First C Zero Run W)].
1:discriminate.
destruct p;try solve[intro Bad;change(None=Some price)in Bad;discriminate].
all:try solve[destruct(rejection_phrase_quote d p)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B);split;[exact(rejecting_local _ _ _ _ R)|exact(rejecting_decl_budget _ _ _ _ _ B)]].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
- apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst;destruct l;[|discriminate Args].
destruct(rejection_phrase_quote d p2)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(rejecting_static_prefix _ R)|exact(rejecting_guard_budget _ _ B)].
- destruct(FLOOKUP guest_table _)as[[ps[b sh]]|]eqn:Fn;[|discriminate].
destruct(rejection_phrase_quote d b)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(rejecting_plain_call _ _ _ _ _ _ Fn R)|exact(rejecting_call_budget _ _ _ _ _ _ _ Fn R B)].
Qed.
Definition nested_reject_quote op:=match dispatch_route op dispatcher with
|Some(route,Some leaf)=>option_map(N.add route)(rejection_phrase_quote 4 leaf)|_=>None end.
Theorem nested_reject_quote_sound {F} op(s t:state 64 F)r k quote:
nested_reject_quote op=Some quote ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
source_work statement_steps dispatcher s=Some k ->no_continuation r /\state_frame t=state_frame s /\k<=quote.
Proof.
intros Check Arg C Zero Run Good W;unfold nested_reject_quote in Check.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try discriminate Check.
destruct(rejection_phrase_quote 4 leaf)as[n|]eqn:Q;[|discriminate Check];injection Check as <-.
destruct(rejection_phrase_quote_sound 4 leaf n Q)as(Reject & Budget).
destruct(dispatch_route_sound _ _ _ Route s Arg)as(_ & Eq & Grade);rewrite Eq in Run;rewrite Grade in W.
destruct(source_work_total statement_steps leaf s)as(j & J);rewrite J in W;injection W as <-.
pose proof(Reject F s C Zero)as End;rewrite Run in End.
exact(conj(proj1 End)(conj(proj2 End)(proj1(N.add_le_mono_l j n cost)(Budget F s t r j C Zero Run Good J)))).
Qed.
End Qz19ac.

Module Qz19ad.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzfa Qz165 Qz166 Qz6f Qzeb Qzec Qzb Qzd Qzf Qzc7 Qz136.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1915 Qz483 Qza0 Qzef1 Qzc4 Qz1919 Qz1e2.
Import Qz19ac.
Definition direct_raise_quote op:option N:=match dispatch_route op dispatcher with
|Some(route,Some(Raise ex e))=>Some(route+statement_steps(Raise ex e))|_=>None end.
Definition empty_dispatch_quote op:=match direct_raise_quote op with
|Some n=>Some n|None=>nested_reject_quote op end.
Local Opaque evaluate dispatcher guest_table.
Lemma direct_raise_quote_sound {F} op(s t:state 64 F)r k quote:
direct_raise_quote op=Some quote ->has_word s(strlit "op")op ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->source_work statement_steps dispatcher s=Some k ->
no_continuation r /\state_frame t=state_frame s /\k=quote.
Proof.
intros Check Arg Run Flow W;unfold direct_raise_quote in Check.
destruct(dispatch_route op dispatcher)as[[route[leaf|]]|]eqn:R;try discriminate Check.
destruct leaf;try discriminate Check;injection Check as <-.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Path & Grade);rewrite Path in Run;rewrite Grade in W.
rewrite source_work_unfold in W;cbn[work_layer prefix_grade]in W;injection W as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _), (eval s e);try solve[injection Run as <- <-;contradiction].
destruct(_ && _)%bool;injection Run as <- <-;[split;[exact Logic.I|split;[reflexivity|lia]]|contradiction].
Qed.
Theorem empty_dispatch_quote_sound {F} op(s t:state 64 F)r k quote:
empty_dispatch_quote op=Some quote ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
source_work statement_steps dispatcher s=Some k ->no_continuation r /\state_frame t=state_frame s /\k<=quote.
Proof.
unfold empty_dispatch_quote;destruct(direct_raise_quote op)as[n|]eqn:D;intros Q Arg C Zero Run Good W.
- injection Q as <-;destruct(direct_raise_quote_sound op s t r k n D Arg Run Good W)as(No & Frame & ->);exact(conj No(conj Frame(N.le_refl _))).
- exact(nested_reject_quote_sound op s t r k quote Q Arg C Zero Run Good W).
Qed.
End Qz19ad.

Module Qz19ae.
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
Definition code_exhausted {F}(s:state 64 F):=exists pc size,
eval s(gas_load(strlit "ev")0)=Some(ValWord pc) /\eval s(gas_load(strlit "ev")56)=Some(ValWord size) /\w2n size<=w2n pc.
Lemma exhausted_frame_selection {F}(s t:state 64 F)k:
code_exhausted s ->evaluate(frame_step_select,s)=(None,t) ->source_work statement_steps frame_step_select s=Some k ->
has_word t(strlit "done")(n2w 1) /\state_frame t=state_frame s /\(k=9 \/k=16 \/k=28).
Proof.
intros(pc & size & Pc & Size & Over) E W.
destruct(choose_frame_step _ _ _ _ _ E W)as[(-> & ->)|(j & Next & J & ->)];[split;[apply bind_same|auto]|].
destruct(choose_frame_step _ _ _ _ _ Next J)as[(-> & ->)|(h & More & H & ->)];[split;[apply bind_same|auto]|].
destruct(scoped_step_work _ _ _ _ _ _ _ More H)as(v & z & g & P & Sel & Work & -> & ->).
change(eval s(gas_load(strlit "ev")0)=Some v)in P;rewrite Pc in P;injection P as <-.
set(en:=set_var(strlit "pc")(ValWord pc)s)in *.
assert(Gr:eval en(Cmp NotLower (Var Local(strlit "pc"))(gas_load(strlit "ev")56))=Some(ValWord(n2w 1))).
{ assert(A:has_word en(strlit "pc")pc)by apply bind_same.
assert(B:eval en(gas_load(strlit "ev")56)=Some(ValWord size))by exact Size.
cbn[eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n.
rewrite(proj2(N.ltb_ge _ _) Over);reflexivity. }
rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;lazymatch type of Sel with context[eval ?st ?q]=>assert(Guard:eval st q=Some(ValWord(n2w 1)))by exact Gr end;rewrite Guard in Sel.
rewrite source_work_unfold in Work;cbn[work_layer]in Work;rewrite Guard in Work.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Sel,Work.
destruct(assignment_state _ _ _ _ Sel)as(v & [= <-] & ->).
split;[apply leave_word;[discriminate|apply bind_same]|split;[reflexivity|right;right;injection Work as <-;reflexivity]].
Qed.
Theorem exhausted_iteration_cleanup {F}(s t:state 64 F)k:
code_exhausted s ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->cleanup_step s t k.
Proof.
intros Ex E W;destruct(scoped_step_work _ _ _ _ _ _ _ E W)as(v & u & n & [= <-] & Body & N & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body N)as(mid & j & h & Sel & J & Fin & H & ->).
assert(B:code_exhausted(before_selection s))by(destruct Ex as(pc & size & P & S & Max);exists pc,size;auto).
destruct(exhausted_frame_selection (before_selection s) mid j B Sel J)as(Done & Same & Cases).
exists mid,u,h;split;[exact Sel|split;[exact Done|split;[exact Same|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End Qz19ae.

Module Qz19af.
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
Import Qz19ae.
Lemma stopped_root_tail {F}(u fin:state 64 F) rest:
has_word u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u /\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(frame_loop_enter _ On)as(w & Guard & NZ & _).
cbn[frame_guard eval]in Guard;rewrite Off in Guard;injection Guard as <-;contradiction NZ;reflexivity.
Qed.
End Qz19af.

Module Qz19b0.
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
Import Qz15 Qz1d9 Qzf50 Qze16 Qz281 Qz8a Qz202 Qz348 Qz3bb Qze91 Qz340 Qzf51 Qzf52 Qz26 Qz7ca Qz7ad Qz2ef Qz9eb Qzaf Qz25e Qz1e.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf53 Qzf4f Qz47d Qzb0 Qz99 Qzc4.
Import Qz6f Qzeb Qzec Qz280 Qzf9 Qzfc.
Lemma matched_restore_work {F}(s:state 64 F) w:
has_word s (strlit "snap") w -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
source_work statement_steps restore_body s=Some 7.
Proof.
intros A B.
assert(G:eval s journal_guard=Some(ValWord(n2w 0))).
{ cbn[journal_guard eval];unfold has_word in A;rewrite A,B.
cbn [ValWord word_cmp];rewrite word_lo_w2n,N.ltb_irrefl;reflexivity. }
change (source_work statement_steps (Seq restore_loop (panLang.Return(Const(n2w 0)))) s=Some 7).
assert(E:evaluate(restore_loop,s)=(None,s)).
{ unfold restore_loop;rewrite evaluate_eqn;cbn[evaluate_body];change (Cmp Lower (Var Local(strlit "snap"))(Var Global(strlit "journal_n"))) with journal_guard;rewrite G;reflexivity. }
rewrite source_work_unfold;cbn[work_layer];rewrite E.
rewrite <-source_work_unfold.
assert(L:source_work statement_steps restore_loop s=Some 4).
{ unfold restore_loop;rewrite source_work_unfold;cbn[work_layer];unfold Qz70.enters_loop;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.

Import Qz1c4 Qz1ae Qzf54.
Lemma matched_restore_call_work {F}(s t:state 64 F) arg w k:
code s=guest_table -> eval s arg=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->
source_work statement_steps (Call(Some(None,None))(strlit "state_restore")[arg]) s=Some k ->
k=statement_steps (Call(Some(None,None))(strlit "state_restore")[arg])+7.
Proof.
intros C A Size E W.
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & p & ls & sh & rv & z & j & Args & L & Run & J & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
erewrite (matched_restore_work _ w) in J;[now injection J as <-|reflexivity|exact Size].
Qed.

Lemma matched_epilogue_work {F}(s t:state 64 F) w rv k:
code s=guest_table -> eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(function_body guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_frame_epilogue) s=Some k -> k<=22.
Proof.
intros C A Size E W.
cbv [function_body guestFn_frame_epilogue body] in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(returned_seq_grade p _ _ _ _ _ (fun a b v H=>falls_through_sound p eq_refl a b _ H) E W)
as(mid & g & h & Choose & G & End & H & ->)end.
rewrite source_work_unfold in H;injection H as <-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
rewrite source_work_unfold in G;cbn[work_layer]in G.
destruct(eval s _)as[[[flag]| |]|]eqn:Guard in Choose;try discriminate Choose;rewrite Guard in G.
destruct(negb _)eqn:Which in Choose;rewrite Which in G.
-
destruct(source_work_total statement_steps (Call(Some(None,None))(strlit "state_restore")[gas_load(strlit "cur_cont")24]) s)as(j & J).
pose proof J as J';rewrite source_work_unfold in J';cbn[work_layer]in J'; unfold gas_load,gas_addr in J'; rewrite J' in G;injection G as <-.
assert(P:j=12) by exact(matched_restore_call_work s mid (gas_load(strlit "cur_cont")24) w j C A Size Choose J). subst j;change(22<=22);lia.
- injection G as <-;change(11<=22);lia.
Qed.

Import Qz206 Qz274 Qz200 Qzbf Qz197 Qz203 Qz207 Qzb1 Qz22.
Lemma matched_root_finish_price {F} (s t:state 64 F) w k:
code s=guest_table -> has_word s (strlit "done")(n2w 1) ->
eval s (gas_load(strlit "cur_cont")24)=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_finish_select,s)=(None,t) -> source_work statement_steps frame_finish_select s=Some k ->
k<=51 /\ has_word t (strlit "go")(n2w 0).
Proof.
intros C D Snap Size Root E W.
assert (On:eval s (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On E W) as (j & Selected & J & K).
destruct (normal_sequence_work _ _ _ _ _ Selected J) as (u & a & b & Skip & A & Remaining & B & ->).
rewrite evaluate_eqn in Skip;injection Skip as <-;rewrite source_work_unfold in A;injection A as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining B) as (z & c & d & Epi & Cost & Branch & U & ->).
pose proof(matched_epilogue_state _ _ w C Snap Size Epi)as Data.
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & fin & g & Args & L & Run & G & -> & ->).
assert (Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
pose proof(matched_epilogue_work (set_locals ls (dec_clock s)) fin w rv g C Snap Size Run G)as CheapEpi.
lazymatch type of Branch with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (R:eval start (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change (eval (state_frame start) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert (Ctl:eval start (Cmp Equal (gas_load(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval] in *;rewrite R;reflexivity).
destruct(take_true_grade _ _ _ _ _ _ Ctl Branch U) as (h & Finish & H & ->).
assert (Cz:code start=guest_table) by (change (code fin=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(guest_quote_sound statement_steps 0 root_finish 14 root_finish_quote start h Cz H) as Cheap.
split.
- change (k=4+(1+1+(1+(1+g)+(7+h)))) in K;lia.
- destruct(seq_done _ _ _ _ Finish) as (x & _ & More);destruct(seq_done _ _ _ _ More) as (y & _ & Put).
destruct(assignment_state _ _ _ _ Put) as (v & [= <-] & ->);apply bind_same.
Qed.


Lemma matched_cleanup_root_budget {F} (s t:state 64 F) w k:
code s=guest_table -> eval s (gas_load(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) -> cleanup_step s t k -> 4+k<=86.
Proof.
intros C Snap Size Root (mid & u & j & _ & D & Same & Run & J & End & Which).
assert (Cm:code mid=guest_table) by (change (code (state_frame mid)=guest_table);rewrite Same;exact C).
assert (Sm:eval mid (gas_load(strlit "cur_cont")24)=Some(ValWord w)) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")24)=Some(ValWord w));rewrite Same;exact Snap).
assert (Nm:FLOOKUP(globals mid)journal_key=Some(ValWord w)) by
(change (FLOOKUP(globals(state_frame mid))journal_key=Some(ValWord w));rewrite Same;exact Size).
assert (Rm:eval mid (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(matched_root_finish_price mid u w j Cm D Sm Nm Rm Run J);lia.
Qed.

Import Qzf56 Qz474.
Theorem unmodified_root_cleanup_budget {F}(s t:state 64 F) k:
code s=guest_table -> unmodified_root s -> cleanup_step s t k -> 4+k<=86.
Proof.
intros C [K Cases] Step.
assert(R:eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ unfold kind_test in K;cbn [eval] in K.
destruct(eval s(gas_load(strlit "cur_cont")16))as[[[kind]| |]|]eqn:E;try discriminate K.
cbn[ValWord word_cmp]in K;destruct(bool_decide(kind=n2w 0))eqn:B in K;[apply bool_decide_spec in B;subst;reflexivity|discriminate K]. }
destruct Cases as [Clean|(w & A & B)].
- pose proof(cleanup_root_budget s t k C Clean R Step);lia.
- exact(matched_cleanup_root_budget s t w k C A B R Step).
Qed.
End Qz19b0.

Module Qz19b1.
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
Import Qz1929 Qz1994 Qz19af Qz2db Qz19ae Qz274 Qz202 Qz8a Qz19b0.
Definition settled_root_entry {F}(s:state 64 F):=
(needs_cleanup s \/code_exhausted s) /\unmodified_root s.
Theorem cleanup_root_trace_result {F}(s t:state 64 F)k:
mapped s ->unmodified_root s ->
(forall u j,evaluate(frame_iteration,dec_clock s)=(None,u) ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->cleanup_step(dec_clock s)u j) ->frame_trace s t k ->
k<=90 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M (Kind & Quiet) AtCleanup Trace.
remember s as entry eqn:Entry in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(4<=90);lia|left;reflexivity].
- set(step:=dec_clock s)in *.
pose proof(AtCleanup u j Iter J)as Cleanup.
pose proof(unmodified_root_cleanup_budget step u j (proj1 M)(conj Kind Quiet) Cleanup)as Price.
destruct Cleanup as(mid & last & h & Select & Done & Frame & Finish & _ & Last & _).
change(state_frame mid=state_frame s)in Frame.
assert(Cm:code mid=guest_table)by(change(code(state_frame mid)=guest_table);rewrite Frame;exact(proj1 M)).
assert(Same:forall ep,evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ intros ep Epi;destruct Quiet as[Clean|(w & Snap & Count)].
- apply(clean_epilogue_state mid ep Cm);[change(eval(state_frame mid)(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Frame;exact Clean|exact Epi].
- apply(matched_epilogue_state mid ep w Cm);[change(eval(state_frame mid)(gas_load(strlit "cur_cont")24)=Some(ValWord w));rewrite Frame;exact Snap|
rewrite(f_equal (@globals _ _) Frame:globals mid=globals s);exact Count|exact Epi]. }
assert(Km:eval mid kind_test=Some(ValWord(n2w 1)))by(exact(eq_trans(f_equal(fun x=>eval x kind_test)Frame)Kind)).
destruct(framed_root_finish_evaluation mid last Done Same Km Finish)as(ep & Ep & Root).
assert(Off:has_word u(strlit "go")(n2w 0)).
{ destruct(normal_decl _ _ _ _ _ _ Iter)as(v & after & [= <-] & Body & ->).
destruct(seq_done _ _ _ _ Body)as(first & Take & Next).
change(evaluate(frame_step_select,before_selection step)=(None,first))in Take;rewrite Select in Take;injection Take as <-.
change(evaluate(frame_finish_select,mid)=(None,after))in Next;rewrite Finish in Next;injection Next as <-.
apply leave_word;[discriminate|exact(root_finish_clears_go ep last Root)]. }
destruct(stopped_root_tail _ _ _ Off Tail)as(-> & ->).
split;[lia|right];exists ep,last;exact(conj(eq_trans Ep Frame)(conj Root Last)).
Qed.
Theorem finished_root_trace_result {F}(s t:state 64 F)k:
mapped s ->settled_root_entry s ->frame_trace s t k ->
k<=90 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M (Needs & Unmodified);apply cleanup_root_trace_result;[exact M|exact Unmodified|].
intros u j Iter J;set(step:=dec_clock s)in *.
destruct Needs as[[H|H]|Ex];[exact(halted_iteration_cleanup step u j H Iter J)| |exact(exhausted_iteration_cleanup step u j Ex Iter J)].
destruct(stopped_iteration_work step u j H Iter J)as(mid & z & h & S & D & Eq & R & W & Last & Cost);exists mid,z,h;auto 10.
Qed.
Theorem finished_root_result {F}(s t:state 64 F)rv k:
mapped s ->settled_root_entry s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
k<=95 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M Ready Run Work;destruct(run_frames_trace s t rv k Run Work)as(fin & j & Trace & End & ->).
destruct(finished_root_trace_result (set_var(strlit "go")(ValWord(n2w 1))s) fin j M Ready Trace)as(Bound & [Same|(ep & last & Eq & Root & Final)]).
- split;[lia|left;exact(eq_trans End Same)].
- split;[lia|right;exists ep,last;exact(conj Eq(conj Root(eq_trans End Final)))].
Qed.

Section Registered.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem finished_root_registered(s t:state 64 F)rv:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->settled_root_entry s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Owned Room Ready Run Reg.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(proj2(finished_root_result s t rv k M Ready Run Work))as[Same|(ep & fin & E & Root & Back)].
- split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)|intros a _;exact(f_equal(fun x=>memory x a)Same)].
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
destruct(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep fin Me Owned Room Root (registered_message_frame s ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Reg))as(G & W).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back G)|].
intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Back)(eq_trans(W a A)(f_equal(fun x=>memory x a)E))).
Qed.
End Registered.
End Qz19b1.

Module Qz19b2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzfa Qz165 Qz166 Qz6f Qzeb Qzec Qzb Qzd Qzf Qzc7 Qz136.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1915 Qz483 Qza0 Qzef1 Qzc4 Qz1919 Qz1e2.
Import Qz19ad Qz206 Qz274 Qz200 Qz203 Qz202.
Definition empty_iteration_quote (op:word 64):=option_map (fun j=>44+j+95) (empty_dispatch_quote op).
Theorem empty_iteration_work {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
frame_stopped t /\exists pc (b:word 8) cap,eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
empty_iteration_quote(w2w b)=Some cap /\k<=cap.
Proof.
intros C Empty Run W NotClean Quoted.
destruct(iteration_dispatch_work s t k C Run W)as[Clean|(pc & b & z & j & Pc & Fetch & J & Either)];[contradiction|].
destruct(Quoted pc b Pc Fetch)as(price & Price).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in *.
destruct Either as[(rv & E & _)|(ex & h & E & Stopped & Handler & Cost)].
- exact(False_rect _ (proj1(empty_dispatch_quote_sound _ en z _ j price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj2(proj2(empty_dispatch_quote_sound _ en z _ j price Price eq_refl C Empty E eq_refl J)))as Bound.
split;[exact Stopped|exists pc,b,(44+price+95);split;[exact Pc|split;[exact Fetch|split;[unfold empty_iteration_quote;now rewrite Price|lia]]]].
Qed.
Definition empty_byte_ledger:=
List.map (fun b=>empty_iteration_quote(n2w(N.of_nat b))) (List.seq 0 256).


Definition quoted_max:=List.fold_right(fun (q:option N) n=>match q with Some k=>N.max k n|None=>n end)0.
Definition empty_byte_max:=Eval vm_compute in quoted_max empty_byte_ledger.


Lemma empty_byte_max_checked:quoted_max empty_byte_ledger=empty_byte_max.
Proof. vm_compute;reflexivity. Qed.
Lemma member_quoted_max qs k:List.In(Some k)qs ->k<=quoted_max qs.
Proof.
induction qs as[|q rest IH];[contradiction|].
intros [E|In];[subst q;apply N.le_max_l|].
specialize(IH In);destruct q;[exact(N.le_trans _ _ _ IH(N.le_max_r _ _))|exact IH].
Qed.
Theorem empty_byte_price_bound (b:word 8) cap:empty_iteration_quote(w2w b)=Some cap ->cap<=empty_byte_max.
Proof.
intros Price;rewrite <-empty_byte_max_checked;apply member_quoted_max.
unfold empty_byte_ledger;apply List.in_map_iff;exists(N.to_nat(w2n b));split.
- rewrite N2Nat.id;exact Price.
- apply List.in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qz19b2.

Module Qz19b3.
Import Qz258.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzfa Qz165 Qz166 Qz6f Qzeb Qzec Qzb Qzd Qzf Qzc7 Qz136.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1915 Qz483 Qza0 Qzef1 Qzc4 Qz1919 Qz1e2.
Import Qz19ad Qz19b2 Qz206 Qz274 Qz200 Qz203 Qz202 Qz2e8 Qz361.
Theorem empty_dispatch_handler {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
exists en last rv err,state_frame en=state_frame s /\has_word en(strlit "err")err /\
evaluate(exception_fn,en)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last.
Proof.
intros C Empty Run W Op Byte.
destruct(frame_iteration_split s t k C Run W)as[Clean|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
destruct(Byte pc b Pc Fetch)as(price & Price).
set(site:=frame_call_state(before_selection s)pc)in *.
destruct(frame_call_execution site u _ j C Fetch Call Grade)as(z & g & J & [(rv & E & _)|(ex & h & E & Handler & H & _)]).
- exact(False_rect _ (proj1(empty_dispatch_quote_sound _ (dispatch_entry site(w2w b)) z _ g price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj1(proj2(empty_dispatch_quote_sound _ (dispatch_entry site(w2w b)) z _ g price Price eq_refl C Empty E eq_refl J)))as Same.
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u ex Cz eq_refl Handler)as(err & ls & v & rv & Id & Arg & Body & Finish).
exists (set_locals ls(dec_clock caught)),v,rv,err;exact(conj Same(conj Arg(conj Body(eq_trans End Finish)))).
Qed.
End Qz19b3.

Module Qz19b4.
Import Qz19b3.
Import Qz258.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzfa Qz165 Qz166 Qz6f Qzeb Qzec Qzb Qzd Qzf Qzc7 Qz136.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1915 Qz483 Qza0 Qzef1 Qzc4 Qz1919 Qz1e2.
Import Qz19ad Qz19b2 Qz206 Qz274 Qz200 Qz203 Qz202 Qz2e8 Qz361 Qzee5 Qz2d0 Qzd9f Qz965 Qzf56 Qz474 Qz257 Qz1e.
Theorem empty_iteration_handler {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
exists en last rv err,state_frame en=state_frame s /\has_word en(strlit "err")err /\
evaluate(exception_fn,en)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last.
Proof. exact(empty_dispatch_handler s t k). Qed.
Local Example exception_root_keys:forallb(fun key=>call_global_check key(preserves_key key 5)exception_fn)
[strlit "cur_cont";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem exception_keeps_matched_root {F}(s t:state 64 F)ev rec err rv w:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->unmodified_root t.
Proof.
intros M E A Fr Cur Gap Kind Snap J Err Run.
destruct(exception_frame_keys s t ev rec err rv _ exception_root_keys M E A Cur Fr Gap Err Run)as(Keys & Words).
assert(Ct:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(now left);exact Cur).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & H & _);change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia).
assert(Read:forall i,i<104 ->i<>32 ->eval t(gas_load(strlit "cur_cont")i)=eval s(gas_load(strlit "cur_cont")i)).
{ intros i B No;unfold gas_load;cbn[eval];rewrite(gas_address_eval s _ _ _ Cur),(gas_address_eval t _ _ _ Ct).
cbn[ValWord mem_load mem_load_f is_wf_shape];rewrite Dom.
destruct(classical_dec _);[rewrite Words by(exact(band_slot_outside ev rec rec i Gap Fit (or_introl eq_refl) B No))|];reflexivity. }
split;[unfold kind_test;cbn[eval];rewrite Read by lia;rewrite Kind;reflexivity|].
right;exists w;split;[rewrite Read by lia;exact Snap|rewrite Keys by(right;now left);exact J].
Qed.
End Qz19b4.

Module Qz19b5.
Import Qz19ad.
Import Qz361.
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
Import Qz1929 Qz1994 Qz19af Qz2db Qz19ae Qz274 Qz202 Qz8a Qz19b0.
Import Qz19b1 Qz19b4 Qz19b2 Qzf0e Qz2e8 Qz489 Qzd9f.
Definition quoted_entry_byte {F}(s:state 64 F):=forall pc (b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price.
Definition matched_empty_root {F}(s:state 64 F):=exists ev rec w,
active_child s ev /\frame_record ev /\scratchStart<=w2n rec /\empty_word s /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n ev /\
eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) /\
eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) /\
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) /\quoted_entry_byte s.

Theorem matched_empty_root_driver {F}(s t:state 64 F)rv k(P:state 64 F->Prop):
mapped s ->matched_empty_root s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,mapped x ->evaluate(root_finish,x)=(None,y) ->P x ->P y) ->
(forall en last err val,state_frame en=state_frame s ->has_word en(strlit "err")err ->
evaluate(exception_fn,en)=(Some(panSem.Return val),last) ->P en ->P last) ->
P s ->k<=99+empty_byte_max /\P t.
Proof.
intros M (ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Kind & Snap & Count & Empty & Byte) Run Work Frame Finish Handler Ps.
destruct(run_frames_trace s t rv k Run Work)as(fin & j & Trace & End & ->).
set(head:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Final:forall (a b:state 64 F),mapped a ->P a ->
(state_frame b=state_frame a \/exists ep last,state_frame ep=state_frame a /\evaluate(root_finish,ep)=(None,last) /\state_frame b=state_frame last) ->P b).
{ intros a b Ma Pa [Same|(ep & last & E & Root & Fm)];[exact(Frame a b Same Pa)|].
apply(Frame last b Fm);apply(Finish ep last);[change(mapped(state_frame ep));now rewrite E|exact Root|exact(Frame a ep E Pa)]. }
remember head as start eqn:Start in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(5+4<=99+empty_byte_max);lia|exact(Frame s t End Ps)].
- set(step:=dec_clock head)in *.
assert(Um:unmodified_root head).
{ split;[unfold kind_test;cbn[eval];change(eval head (gas_load(strlit "cur_cont")16))with(eval s(gas_load(strlit "cur_cont")16));rewrite Kind;reflexivity|right;exists w;auto]. }
destruct(classic(cleanup_step step u j))as[Cleanup|Non].
+ assert(All:forall z n,evaluate(frame_iteration,dec_clock head)=(None,z) ->source_work statement_steps frame_iteration(dec_clock head)=Some n ->cleanup_step(dec_clock head)z n).
{ intros z n E W;fold step in E,W;rewrite Iter in E;rewrite J in W;injection E as <-;injection W as <-;exact Cleanup. }
destruct(cleanup_root_trace_result head fin _ M Um All (frames_stepped head u fin j rest On Iter J Tail))as(B & Ef).
split;[lia|exact(Frame fin t End(Final head fin M (Frame s head eq_refl Ps) Ef))].
+ destruct(empty_iteration_work step u j (proj1 M) Empty Iter J Non Byte)as(Stop & pc & b & cap & Pc & Fetch & Price & Cost).
destruct(empty_iteration_handler step u j (proj1 M) Empty Iter J Non Byte)as(en & last & val & err & Begin & Arg & Body & Last).
change(state_frame en=state_frame s)in Begin.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Begin;exact M).
assert(Ml:mapped last)by(exact(mapped_preserved _ _ _ _ Body Me)).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Last;exact Ml).
assert(After:unmodified_root last).
{ apply(exception_keeps_matched_root en last ev rec err val w Me);try assumption;
match goal with |- ?Z=>let app:=eval pattern en in Z in lazymatch app with ?Q _=>change(Q(state_frame en));rewrite Begin;assumption end end. }
assert(Settled:settled_root_entry u)by(split;[left;right;exact Stop|change(unmodified_root(state_frame u));rewrite Last;exact After]).
destruct(finished_root_trace_result u fin rest Mu Settled Tail)as(Bound & Ef).
pose proof(empty_byte_price_bound b cap Price);split;[lia|].
apply(Frame fin t End);apply(Final u fin Mu);[exact(Frame last u Last(Handler en last err val Begin Arg Body(Frame s en Begin Ps)))|exact Ef].
Qed.
End Qz19b5.

Module Qz19b6.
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
Import Qz199d Qz1997 Qzd80 Qzd77 Qz1532 Qz1999 Qz1684 Qz257.
Import Ast.
Import Qzf Qzd.
Import Qz361.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz19b5 Qz19b1 Qz280 Qz2de Qzd9f Qz2c4 Qze74 Qz19b2 Qz2d0.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.







End PairedDispatch.
End Qz19b6.

Module Qz19b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz361.
Import Qz199d.
Import Qz2d0.
Import Qz6f.
Import Qzeb.
Import Qz26.
Import Qz19a8.
Import Qz1583.
Import Qz150d.
Import Qzcf0.
Import Qz7ca.
Import Qz1e3.

Import Qz352.
Import Qzd9f.
Import Qz1931.
Import Qz47d Qzf54 Qz47e Qz203 Qz474 Qz47b Qz47c Qz2de Qzf4f Qzc4 Qz280 Qz22 Qz206 Qzb Qz12c Qz1573 Qzd8c Qzdfe Qzd80 Qzd77 Qz13fc Qzecc Qz1567 Qz1a0 Qz258 ProtectedGlobal Qz257 Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1994 Qz1999 Qz1997 Qz1949 Qz2ef Qz1928 Qz199c Qz13fd Qze74 Qz1684 Qz13fa Qz257 Qz47e Qzf54 Qzc4 Qz203 Qz200 Qz206 Qz2c4.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz19a9 Qz1928 Qz2de Qz769 Qz12c.

(* The tx+40 table floor carried for P5. *)
Definition tx40_floor {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(load_table(memory s)tx 40).

(* placed_beacon_driver_pair with an extra memory predicate Q carried through the driver; the
   original is the instance Q := True. *)




(* placed_beacon_driver_priced with the extra predicate Q; the blob dispatch (opcode 74) keeps Q as a
   separate obligation. *)




Import Parameters.
Import Qz19b6 Qz19b5 Qz19b1 Qz13fd.
(* paired_quoted_driver / paired_settled_driver with the extra predicate Q. *)
End Qz19b7.

Module Qz19b8.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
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
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qz19f.
Lemma empty_message_access_group {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->root_known_empty s(load_table(memory s)msg 152) ->
root_known_empty s(load_table(memory s)msg 160) ->
exists other,linked_access_group s hp msg other.
Proof.
intros(h & old & fresh & warm & H & Al & Hi & Bs & Tx & Fence & Msg & Bound & BG & TG & Bl & Tr & W & G & ND & Owned) Heap EA EB.
unfold heap_ptr_at in H;rewrite Heap in H;injection H as ->.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
unfold load_table in EA,EB;unfold gas_cell in Sa,Sb;rewrite Sa in EA;rewrite Sb in EB.
exists(old++fresh),a,b;split;[exact W|split;[left;exact EA|split;[left;exact EB|eexists;split;[exact G|exact ND]]]].
Qed.
End Qz19b8.

Module Qz19b9.
Import Qzd80 Qzd7c Qzdfe.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze76 Qze7d Qze7e Qze80 Qze81 Qze85 Qzd02 Qz350 Qz4b6.
Import Qze13.
Import Qz1151 Qz110d Qz1152 Qzcf9 Qz9cb.
Import Qz19b8 Qzf10 Qzd81 Qz19f Qz769 Qz1153.
Definition message_warm_order {F}(s:state 64 F)msg:=
w2n msg+176<=w2n(load_table(memory s)msg 152) /\w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160).
Lemma initialized_message_warm_order input ctxt s0 k wrapper msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start system_route wrapper ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock wrapper ->has_word wrapper(strlit "m")msg ->
message_warm_order wrapper msg.
Proof.
intros D start W U P Time Name;destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D W U P Time Name)
as(a & b & hp & (_ & A) & (_ & B) & _ & Low & Order & _).
unfold message_warm_order,load_table;unfold gas_cell in A,B;rewrite A,B;exact(conj Low Order).
Qed.
Lemma message_warm_order_frame {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->(forall addr,contained_word msg 176 addr ->memory t addr=memory s addr) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros Fit Keep;unfold message_warm_order,load_table;rewrite !Keep by(unfold contained_word;rewrite frame_slot_offset by lia;lia);trivial.
Qed.
End Qz19b9.

Module Qz19ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Section Loop.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Definition guarded_transaction_state(s:state 64 F):=mapped s /\ inv s /\ gas_cell s bo 24=gas_cell first bo 24 /\ block_receipt_rows s bs bo arr.
Local Abbreviation guard:=guarded_transaction_state.
Lemma guarded_transaction_frame u v:state_frame v=state_frame u ->guard u ->guard v.
Proof.
intros E (Mu & Iu & Word & Rows);split.
- change(mapped(state_frame v));rewrite E;exact Mu.
- split;[exact(ordinary_request_frame bo arr pl rows n bs _ u v Mu E Iu)|].
split;[change(gas_cell(state_frame v) bo 24=gas_cell first bo 24)|change(block_receipt_rows(state_frame v)bs bo arr)];rewrite E;assumption.
Qed.
Theorem guarded_transaction_entry en:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->guard en.
Proof.
intros M B U P Seed Body At Cut.
refine(reached_transaction_entry_invariant start lower guard guarded_transaction_frame _ Body en M At Cut Seed).
intros u v rv Site Run T (Mu & [Out Cat] & Word & Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
- intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.
End Loop.
End Qz19ba.

Module Qz19bb.
Import Qzd77.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd7f Qzd78 Qzd79 Qzd7b Qza12 Qzd81 Qz89e Qzc45 Qz84d Qz1a0 Qza0f Qza0c Qz819 Qzd75 Qz987 Qz988 Qzd69 Qzd71 Qzd Qzb Qz1d0 Qzf12 Qz1e Qz12c Qz848 Qz26 Qz2ef Qz1db Qzc4 Qz9b.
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
Import Qzc44.
Import Qzd73 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.
Import Qzd77.
Import Qzd78 Qzc45 Qza12 Qza01 Qzd81 Qz81b Qza11 Qz819 Qz80b Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the gap between the state_init key buffer and the block output record: it holds sk_buf, the
   journal, the payload header and the block environment record. Table segments never lie in it:
   prepare_block_instances builds the block rows below block_key_address bs and later segments are
   allocated above bo. A geometric condition on table segments only. *)
Definition environment_gap (bs bo:word 64)(b:word 64)(n:N):Prop:=
b=block_key_address bs /\n=w2n bo-w2n(block_key_address bs).










(* the seed: prepare_block_instances, also placing every block row below block_key_address bs *)



(* growth: an htab_set on a grouped table keeps the gap, through insert_in_table_group on owns plus the gap *)



(* the reader: a ready table whose segments avoid the gap is away from the environment record *)



(* the reusable segment lower bound: every segment of a ready table lies at or above its header,
   so a table whose header is above the environment record is away from it *)
End Qz19bb.

Module Qz19bc.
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

Import Qz114a Qz131b Qz183e Qz184e Qz30c Qz96 Qz17fa Qz1847.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1838 Qz1852 Qz180e Qz10dc Qzc93 Qzd39 Qzc44 Qzd73.
Import Qz1865 Qzc45 Qz145a Qz1839 Qza12 Qz848 Qzc42 Qz849 Qz84d Qz9b.
Theorem initial_block_receipt_rows {F}(s:state 64 F)bs bo arr:
sourceBase<=w2n bs ->initial_block_tables s bs ->w2n(block_key_address bs)<=w2n bo ->block_receipt_rows s bs bo arr.
Proof.
intros Low (Room & Key & Order) Before hp items Bind Ready.
destruct(record_instances s bs (block_key_address bs)(block_rows++[account_index_table])(heap_next bs(n2w 80))
ltac:(lia) block_row_compatible Order)as(initial & Fields & Ordered).
assert(Eq:items=initial).
{ apply(bound_instance_list_unique s hp (block_key_address bs) bs _ items initial Bind Fields Ready).
intros item I;destruct(ordered_instance_range s _ _ _ item Ordered I)as(stop & _ & Max & R);exact(instance_grow_floor s stop _ item R Max). }
subst items;apply(ordered_receipt_gap _ _ _ _ _ _ Ordered);now left.
Qed.

Theorem beacon_initial_block_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
sourceBase<=w2n bs /\initial_block_tables first bs /\w2n(block_key_address bs)<=w2n bo.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(unique_beacon_call_state start b0 b (evaluate_decls_functions _ guestAst s0 D)B0 At));subst b0.
destruct Catalog as((Bs & _ & _ & Rlo & Rend & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _) & _).
destruct W as(_ & Owner & _).
change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs))in Bs;rewrite Frame in Bs.
change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(state_frame f0))(strlit "bo")=Some(ValWord out))in Name;rewrite Fm in Name.
change(FLOOKUP(globals(state_frame first))(strlit "bo")=Some(ValWord bo))in Bo;rewrite Frame in Bo.
rewrite Bo in Name;injection Name as <-.
split;[lia|split;[|lia]].
change(initial_block_tables(state_frame first)owner);rewrite Frame,<-Fm;exact Initial.
Qed.

Theorem beacon_block_receipt_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
block_receipt_rows first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(beacon_initial_block_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)
as(Low & Initial & Bound);exact(initial_block_receipt_rows first bs bo arr Low Initial Bound).
Qed.
End Qz19bc.

Module Qz19bd.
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
Import Qzf Qzd Qz1d0 Qz1e Qz15 Qz2ef Qz1db Qz1e3 Qz4b6 Qzc94 Qz10f8 Qz209 Qz208 Qz351 Qz1d1 Qza1 Qz50a Qza2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition systems_to_loop:=spine_route block_tx_spine first_system_site.
Example systems_loop_route:unique_route systems_to_loop block_tx_spine first_system_site (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem systems_before_loop {F}(start initial:state 64 F):
mapped start ->reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)initial ->
exists first,reached Qz15.entry_call start first_system_site first /\
follows_route systems_to_loop first_system_site first (Seq tx_loop tx_loop_tail)initial.
Proof. intros M At;exact(recover_route _ _ _ _ start initial systems_loop_route (proj1 M) At). Qed.
Import Qz50a Qza2.
Definition early_fresh:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition early_ancestor:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[Const(n2w 1)].
Definition early_system(p:prog 64):=match p with panLang.Call(Some(None,None)) f _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition before_loop_effect(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f []=>bool_decide(f=strlit "state_fresh_tx")
|panLang.Call(Some(None,None)) f [Const n]=>bool_decide(f=strlit "track_ancestor_access") && bool_decide(n=n2w 1)
|panLang.Call(Some(None,None)) f [_;_;_]=>bool_decide(f=strlit "process_unchecked_system_transaction")
|_=>false end.
Lemma classify_loop_effect p:before_loop_effect p=true ->p=early_fresh \/p=early_ancestor \/early_system p=true.
Proof.
destruct p;try discriminate;unfold before_loop_effect;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate;
intros Check;repeat match type of Check with _ && _=true=>apply andb_true_iff in Check as[Check Num] end;
try apply bool_decide_spec in Check;try apply bool_decide_spec in Num;subst;auto using eq_refl.
Qed.
Fixpoint loop_prefix_check(p:prog 64):bool:=if block_tx_spine p then true else match p with
|Dec _ _ _ q=>loop_prefix_check q
|Seq a b=>(read_only no_reads a ||before_loop_effect a) && loop_prefix_check b
|_=>false end.
Example system_effects_checked:
spine_check systems_to_loop block_tx_spine block_tx_spine first_system_site=true /\loop_prefix_check first_system_site=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma loop_prefix_effects {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,memory_globals a=memory_globals b ->P a ->P b) ->
(forall a u v,before_loop_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->loop_prefix_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [loop_prefix_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [loop_prefix_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [loop_prefix_check]in Check;rewrite H in Check;discriminate Check.
Qed.
End Qz19bd.

Module Qz19be.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz150d Qz150b Qz1751 Qzd5b Qz1752 Qzd37 Qzd35 Qz208 Qz1e2 Qz953 Qz12c Qz1a0 Qz96 Qzb Qz2ef Qz1e Qz15 Qzf Qzd Qz1dd Qz1d0 Qz1e3 Qz30c Qz7ca Qza14 Qza16 Qzd71 Qzd39 Qz432 Qz1306 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qzc7 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9 Qz9ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1865 Qz150b Qz1866 Qz1839 Qz84d Qzc42 Qzc45 Qz145a Qza12 Qzd7b Qzd75 Qz1448 Qz1459 Qz819 Qz3c6.
Lemma sparse_frame_block_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _) H Dom Byte Keep Sep.
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(BindT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ eapply (ProofBatch0069.Qz150b.keep_block_slots s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
assert(G:instance_group t hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp hp _ items Group (N.le_refl _) Dom Byte).
intros q b len a In S (Lo & Hi).
pose proof(instance_span s hp q b len (proj1(proj1 Group q In)) S)as(Lower & End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
pose proof(proj2(proj1 Group q In)bs 80 b len (or_introl(conj eq_refl eq_refl)) S)as Apart.
unfold segment_apart in Apart;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique t top hp bs _ xs items Slots BindT Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.




Theorem ancestor_block_rows {F}(s t:state 64 F)bo arr pl rows n bs cell property:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->represented_rows s bs property ->represented_rows t bs property.
Proof.
intros M Run C Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:has_word en(strlit "offset")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(ancestor_return_word_frame en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
eapply(sparse_frame_block_rows s (set_locals(locals s)last)bs pl rows n bo arr cell hp property C H Dom Byte);[|exact Sep].
intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem ancestor_receipt_rows {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->block_receipt_rows s bs bo arr ->block_receipt_rows t bs bo arr.
Proof. exact(ancestor_block_rows s t bo arr pl rows n bs cell (receipt_separated_items bo arr)). Qed.
End Qz19be.

Module Qz19bf.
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
Import Qzf Qzd Qz1d0 Qz1e Qz15 Qz2ef Qz1db Qz1e3 Qz4b6 Qzc94 Qz10f8 Qz209 Qz208 Qz351 Qz1d1 Qza1 Qz50a Qza2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19bd Qz17ec Qz30c Qz1e2 Qz114a Qzcf9.
Local Abbreviation loop_entry:=(Seq tx_loop tx_loop_tail).
Local Example distinct_systems_to_loop:route_distinct systems_to_loop first_system_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem unique_transaction_loop_entry {F}(start u v:state 64 F):
mapped start ->reached Qz15.entry_call start loop_entry u ->
reached Qz15.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(systems_before_loop start u M A)as(b & R & P).
destruct(systems_before_loop start v M B)as(c & S & Q).
assert(E:b=c)by(exact(unique_beacon_call_state start b c (proj1 M) R S));subst c.
exact(follows_det _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M R)) distinct_systems_to_loop P Q).
Qed.

Theorem transaction_loop_entry_cut {F}(start en init:state 64 F) lower:
mapped start ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
reached Qz15.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(reached_transaction_history_path start en M At)as(i & head & j & ls & rv & ret & I & P & _).
rewrite <-(unique_transaction_loop_entry start i init M I R).
exact(N.le_trans _ _ _ T (path_clock_bound _ _ _ _ P)).
Qed.
End Qz19bf.

Module Qz19c0.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz15 Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755 Qz1757.
Open Scope N_scope.

Definition block_environment_rows {F}(s:state 64 F) bs bo:=
represented_rows s bs (fun items=>forall row,List.In row items ->apart_from(environment_gap bs bo)row).

Theorem decoder_environment_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr ws rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs ws ->block_environment_rows s bs bo ->block_environment_rows t bs bo.
Proof.
intros M B U P Cut At Run C Gap.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(proj2(older_block_rows s t bs pl rows n bo arr ws h _ C H Dom Byte Older Gap)).
Qed.

Theorem guarded_transaction_environment_rows {F}(start first en:state 64 F) lower bo arr pl rows n bs ws:
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
let combined:=fun u=>guard u /\block_environment_rows u bs bo in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->combined init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->combined u ->combined v) ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->combined en.
Proof.
intros guard combined M B U P Init Body At Cut.
refine(reached_transaction_entry_invariant start lower combined _ _ Body en M At Cut Init).
- intros u v E [G Gap];split;[exact(guarded_transaction_frame _ _ _ _ _ _ _ _ u v E G)|].
change(block_environment_rows (state_frame v) bs bo);rewrite E;exact Gap.
- intros u v rv Site Run T [(Mu & [Out Cat] & Word & Receipt) Gap].
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Receipt)as(E & End).
split;[|exact(decoder_environment_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Gap)].
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+ exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Site Run Out).
+ intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.

Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qz17fa Qzf Qzd.
Lemma initial_environment_rows {F}(s:state 64 F) bs bo:
sourceBase<=w2n bs ->initial_block_tables s bs ->block_environment_rows s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k (-> & ->) Seg.
pose proof(initial_block_receipt_rows s bs (block_key_address bs) bo Low Init (N.le_refl _) hp items Bind Ready row In x k Seg)as Apart.
unfold segment_apart,receipt_region_size in *;lia.
Qed.




Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.




Import finite_map.
Import string.
Import mlstring.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz19c0.

Module Qz19c1.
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
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition block_decode_site(p:prog 64):=match p with DecCall _ _ f _ (Seq Skip (Seq (Call _ g _) _))=>bool_decide(f=strlit "decode_transaction") && bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:
forallb(cut_entry alloc_output_mark block_decode_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark block_decode_site before_block_output Qz15.entry_call=true /\
before_cut alloc_output_mark block_decode_site before_block_output tx_iteration=false /\
forallb(excluded_entry block_decode_site Qz5d5.writer_family)(functions guestAst)=true /\
excludes_site block_decode_site Qz5d5.writer_family allocate_output=true /\
forallb(excluded_entry block_decode_site clear_family)(functions guestAst)=true /\excludes_site block_decode_site clear_family clear_output=true /\
block_decode_site output_init=false /\block_decode_site(Seq clear_output output_tail)=false /\block_decode_site tx_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem iteration_record_frontier {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start tx_iteration s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n bo+88<=w2n hp.
Proof.
intros M B Prior Saved At Time Bo.
destruct(block_record_at_observer block_decode_site tx_iteration start s lower decoder_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:guest_arenas s).
{ eapply(paired_source_arena block_decode_site start s tx_iteration lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ord|apply Room]].
Qed.
End Qz19c1.

Module Qz19c2.
Import Qzb.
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
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qz209 Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz1110.
Definition previous_slot_writes {F}(start:state 64 F)lower bo off limit:=
forall initial head j finish en z rv,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)initial ->
earlier_transactions initial head j ->N.of_nat j<limit ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,finish) ->reached tx_iteration(dec_clock head)tx_body en ->
has_word en(strlit "index")(n2w(N.of_nat j)) ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.


Theorem prior_slots_on_loop_prefix {F}(start initial head:state 64 F) j lower bo off limit:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->previous_slot_writes start lower bo off limit ->
reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached Qz15.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Loop (prefix_loop_path _ _ _ Past))as Visit.
destruct(loop_enters_children _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Init Bo Small ltac:(lia) ltac:(lia))as(Bp & Old).
pose proof(prefix_ordinal _ _ _ Past (reached_first_ordinal _ _ M Init))as Ix.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
destruct(indexed_iteration_states (dec_clock prior) finish (N.of_nat j) (proj1 Mi) Ix Run)
as(d & dz & en & z & val & rv & DecodeAt & Decode & Min & Reach & Index & Men & Body & Out & _ & Gin).
destruct(iteration_record_frontier start (dec_clock prior) lower bo M B U P Iter ltac:(lia) Bp)
as(hp & fp & sp & Ptr & Ord & Room).
assert(Pd:arena_pointers d hp fp sp)by(unfold arena_pointers;rewrite Gin;exact Ptr).
destruct(decoder_prior_word d dz hp fp sp val (bo+n2w off)%w (path_mapped _ _ _ _ Mi DecodeAt) Pd Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) Decode)
as(_ & _ & _ & _ & Input).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) Reach))as Name.
pose proof(Frame initial prior j finish en z rv Init Past ltac:(lia) Guard Run Reach Index Body ltac:(lia) (eq_trans Name Bp))as Keep.
split.
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock prior) (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) _ _ Run);exact Bp.
- rewrite Out,Keep,Men,Input,Min;exact Old.
Qed.
Theorem reached_indexed_slot {F}(start en:state 64 F) lower bo off i:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->previous_slot_writes start lower bo off i ->
reached Qz15.entry_call start tx_body en ->has_word en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->
exists initial,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail) initial /\
reached (Seq tx_loop tx_loop_tail) initial tx_body en /\
(FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->
memory en(bo+n2w off)%w=memory initial(bo+n2w off)%w).
Proof.
intros M B U P Frame Site Ix Cap Cut Small.
destruct(reached_transaction_caller_edge start en M Site)as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(decoder_before_dispatch_path start u M Dispatch)as(iter & ls & rv & last & At & Inner & Call & Decode & G2 & Mem2 & Dom2 & Iv).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(initial & j & Init & Past).
assert(Branch:reached tx_iteration (dec_clock head) tx_body en)by(eapply reached_child;eassumption).
pose proof(path_clock_bound _ _ _ _ Branch)as Time.
assert(Visit:reached Qz15.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
exists initial;split;[exact Init|split].
- eapply reached_trans;[|exact Branch]. eapply reached_child;[|exact Edge].
eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Past)].
- intro Bo;assert(CutHead:lower<=clock head)by(change(clock en<=clock head-1)in Time;lia).
pose proof(prefix_ordinal _ _ _ Past (reached_first_ordinal _ _ M Init))as Ordinal.
assert(Same:N.of_nat j=i).
{ assert(J:has_word en(strlit "index")(n2w(N.of_nat j)))by(unfold has_word;rewrite Index,Iv;exact Ordinal);unfold has_word in Ix,J;rewrite J in Ix;injection Ix as Eq.
pose proof(prefix_rank _ _ _ Past (proj2(path_mapped _ _ _ _ M Init)))as(_ & Rank).
pose proof(transaction_rank_cap initial)as R;assert(transaction_capacity<18446744073709551616)by(vm_compute;reflexivity).
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;exact Eq. }
destruct(prior_slots_on_loop_prefix start initial head j lower bo off i M B U P Frame Init Past Bo Small CutHead ltac:(lia))as(Bh & Eh).
destruct(iteration_record_frontier start (dec_clock head) lower bo M B U P At ltac:(lia) Bh)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(decoder_prior_word (set_locals ls(dec_clock(dec_clock head))) last hp fp sp rv (bo+n2w off)%w Mi Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) Decode)as(_ & _ & _ & _ & Keep).
rewrite Mem,Mem2,Keep;exact Eh.
Qed.
End Qz19c2.

Module Qz19c3.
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
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19c1 Qz10d5 Qz10d7.
Import SourceSemantics.


Import Qzb.

Import Qzc94 Qzc8e Qz30c.
Import Qz209 Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz1110.
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz15.
Import Qz19c1 Qz10d5 Qz10d7.
Import Qz70 Qz9af Qz257 Qz6c5 Qzd36 Qz479 Qz1e3 Qza14 Qzd04 Qzd02.
Import Qz19c2.

Example environment_name_checked:forallb(Qz257.entry_ok(strlit "be")outside_block_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

(* a word below the block state survives the transaction decoder into the reached process_transaction entry *)
Theorem transaction_entry_word input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
exists iter,reached Qz15.entry_call start tx_iteration iter /\reached tx_iteration iter tx_body en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals iter)(strlit "be") /\
forall bo target,FLOOKUP(globals iter)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->memory en target=memory iter target.
Proof.
intros D start M B Prior Saved At Time.
destruct(reached_transaction_caller_edge start en M At)as(u & U & Edge & Ge & Me & _ & _).
destruct(decoder_before_dispatch_path start u M U)as(iter & ls & rv & last & Iter & IU & Entry & Dec & Gu & Mu & _ & _).
pose proof(reached_trans _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as IE.
pose proof(path_clock_bound _ _ _ _ IE)as Ct.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
exists iter;split;[exact Iter|split;[exact IE|split]].
- exact(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) IE)).
- intros bo target Bo Small.
destruct(iteration_record_frontier start iter lower bo M B Prior Saved Iter ltac:(lia) Bo)as(hp & fp & sp & Ptr & Ord & Room).
destruct Entry as(vs & Args & Look & Ls).
assert(Md:mapped(set_locals ls(dec_clock iter)))by exact Mi.
destruct(decoder_prior_word _ last hp fp sp rv target Md Ptr Ord ltac:(lia) Dec)as(_ & _ & _ & _ & Keep).
rewrite Me,Mu,Keep;reflexivity.
Qed.

(* the per-transaction obligation: a returning process_transaction keeps its own block environment word be+32 *)
Definition returning_environment_word {F}(start:state 64 F) lower:=forall en z rv be,
reached Qz15.entry_call start tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.

(* as IterationDecoderOperand.iteration_decoder_preserves_operand, for any cell below the block output record *)
Theorem iteration_decoder_below_output input ctxt s0 k s t lower bo target work:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start tx_iteration s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->
evaluate(tx_iteration,s)=(None,t) ->source_work statement_steps tx_iteration s=Some work ->
exists entry z rv, reached tx_iteration s tx_body entry /\ evaluate(tx_body,entry)=(Some(panSem.Return rv),z) /\ memory entry target=memory s target /\memory_globals t=memory_globals z.
Proof.
intros D start M B Prior Saved At Time Bo Small Run Work.
destruct(iteration_record_frontier start s lower bo M B Prior Saved At Time Bo)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(completed_tx_iteration s t work (proj1 Ms) Run Work)as(d & dz & en & z & tx & rv & cost & proc & Decode & _ & _ & Dom & Code & InMem & OutMem & EndMem & Exec & _ & _ & Reach & _).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:arena_pointers d hp fp sp)by(unfold arena_pointers;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
destruct(decoder_prior_word d dz hp fp sp tx target Md Pd Ord ltac:(lia) Decode)as(_ & _ & _ & _ & Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g target)InMem).
Qed.

Lemma earlier_transactions_word input ctxt s0 k initial head j lower bo be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->returning_environment_word start lower ->
reached Qz15.entry_call start tx_loop initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->lower<=clock head ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals head)(strlit "be")=Some(ValWord be) /\
memory head(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Loop Bs Be Small Cut;[auto|].
pose proof(reached_trans _ _ _ _ _ _ Loop (prefix_loop_path _ _ _ Past))as Visit.
destruct(loop_enters_children _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Loop Bs Be Small ltac:(lia))as(Bp & Ep & Old).
destruct(source_work_total statement_steps tx_iteration (dec_clock prior))as(w & Price).
assert(Bi:FLOOKUP(globals(dec_clock prior))(strlit "bo")=Some(ValWord bo))by exact Bp.
destruct(iteration_decoder_below_output input ctxt s0 k (dec_clock prior) finish lower bo(be+n2w 32)%w w D M B U P Iter ltac:(lia) Bi Small Run Price)as(en & z & rv & Reach & Body & Input & Out).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
assert(Ee:FLOOKUP(globals en)(strlit "be")=Some(ValWord be)).
{ rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) Reach));exact Ep. }
pose proof(Frame _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Reach) Body ltac:(lia) Ee)as Keep.
split;[|split].
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) _ _ Run);exact Bp.
- rewrite(run_keeps_key _ _ environment_name_checked (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) _ _ Run);exact Ep.
- rewrite(f_equal fst Out:memory finish=memory z),Keep,Input;exact Old.
Qed.

(* the block environment word, kept by every returning transaction, reaches each process_transaction entry *)
Theorem reached_entry_word input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->returning_environment_word start lower ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
exists initial,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail) initial /\
reached (Seq tx_loop tx_loop_tail) initial tx_body en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals initial)(strlit "be") /\
forall bo be,FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Site Cut.
destruct(transaction_entry_word input ctxt s0 k en lower D M B U P Site Cut)as(iter & At & Inner & Be & Words).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(initial & j & Init & Past).
pose proof(path_clock_bound _ _ _ _ Inner)as Time.
assert(Visit:reached Qz15.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
assert(ToHead:reached (Seq tx_loop tx_loop_tail) initial tx_loop head).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Past)]. }
assert(Whole:reached (Seq tx_loop tx_loop_tail) initial tx_body en).
{ eapply reached_trans;[|exact Inner]. eapply reached_child;[exact ToHead|exact Edge]. }
exists initial;split;[exact Init|split;[exact Whole|split]].
- exact(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1(path_mapped _ _ _ _ M Init)) (eq_refl:keeps_key(strlit "be")outside_block_callers(Seq tx_loop tx_loop_tail)=true) Whole)).
- intros bo be Bs Ee Small.
destruct(earlier_transactions_word input ctxt s0 k initial head j lower bo be D M B U P Frame Visit Past Bs Ee Small ltac:(change(clock en<=clock head-1)in Time;lia))as(Bh & _ & Eh).
rewrite(Words bo _ Bh Small);exact Eh.
Qed.
End Qz19c3.

Module Qz19c4.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1855 Qz2ab Qz250 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757 Qz1755.
Open Scope N_scope.

Import finite_map.
Import string.
Import mlstring.
Import Qz185a Qz10c0.
Import Qz1866 Qz19c3 Qz257 Qzff3.
Lemma same_memory_represented_rows {F}(s t:state 64 F)bs prop:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
represented_rows s bs prop ->represented_rows t bs prop.
Proof.
intros D B Mem Sep hp xs Bind Ready.
apply(Sep hp xs).
- clear Ready;induction Bind as[|row item rs items R Rest IH];constructor;[|exact IH].
destruct R as((Dom & Read) & Fields);split;[split|exact Fields].
+ now rewrite <-D.
+ unfold gas_cell in *;now rewrite <-Mem.
- intros r I;destruct(Ready r I)as(L & W & S & C).
split;[exact L|split;[exact W|split;[exact S|]]].
exact(table_contents_frame t s hp hp _ _ _ (table_lanes r) _ C (N.le_refl _) W eq_refl
(eq_sym D)(eq_sym B)(fun b len a _ _=>eq_sym(Mem a))).
Qed.

Lemma same_memory_receipt_rows {F}(s t:state 64 F)bs bo arr:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
block_receipt_rows s bs bo arr ->block_receipt_rows t bs bo arr.
Proof.
intros D B Mem R;exact(same_memory_represented_rows s t bs _ D B Mem R).
Qed.
End Qz19c4.

Module Qz19c5.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qzf Qzd.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import finite_map.
Import string.
Import mlstring.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Import Qz19c0 Qz1865 Qz1839 Qz19bb Qza12 Qza0c Qz81e.
Import Qz1513 Qz7b0 Qz1866 Qz7b1 Qz1d0.
Import Qz7f8 Qza1 Qza2 Qz19c4 Qz7f7 Qz7b2 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the environment gap [key, bo) is the receipt interval with its base lowered to the block key
   buffer: block rows separated from [key, arr+128) are separated from both *)
Lemma environment_rows_from_receipt_base {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_receipt_rows s bs(block_key_address bs)arr ->block_environment_rows s bs bo.
Proof.
intros Lo Hi R hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold segment_apart,receipt_region_size in *;lia.
Qed.

Lemma receipt_rows_from_base {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_receipt_rows s bs(block_key_address bs)arr ->block_receipt_rows s bs bo arr.
Proof.
intros Lo Hi R hp items Bind Ready row In x k Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold segment_apart,receipt_region_size in *;lia.
Qed.

Lemma receipt_base_from_rows {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_environment_rows s bs bo ->block_receipt_rows s bs bo arr ->block_receipt_rows s bs(block_key_address bs)arr.
Proof.
intros Lo Hi E R hp items Bind Ready row In x k Seg.
pose proof(E hp items Bind Ready row In _ _ x k(conj eq_refl eq_refl)Seg)as A.
pose proof(R hp items Bind Ready row In x k Seg)as B.
assert(Pos:0<k).
{ destruct(Ready row In)as(_ & _ & St & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];lia. }
unfold segment_apart,receipt_region_size in *;lia.
Qed.

(* one row frame for a system return, stated for the lowered base, gives both separations *)
Theorem system_rows_from_base_frame {F}(s t:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
(block_receipt_rows s bs(block_key_address bs)arr ->block_receipt_rows t bs(block_key_address bs)arr) ->
block_environment_rows s bs bo ->block_receipt_rows s bs bo arr ->
block_environment_rows t bs bo /\block_receipt_rows t bs bo arr.
Proof.
intros Lo Hi Frame E R.
pose proof(Frame(receipt_base_from_rows s bs bo arr Lo Hi E R))as T.
exact(conj(environment_rows_from_receipt_base t bs bo arr Lo Hi T)(receipt_rows_from_base t bs bo arr Lo Hi T)).
Qed.

(* represented rows only read the state frame *)
Lemma represented_rows_frame {F}(u v:state 64 F) bs property:
state_frame v=state_frame u ->represented_rows u bs property ->represented_rows v bs property.
Proof. intros E R;change(represented_rows(state_frame v)bs property);rewrite E;exact R. Qed.

(* incorporation: any frame-invariant state property crosses incorporate_tx_into_block given its two
   call-level steps, the builder incorporation call and the merge body *)



(* the row residuals for incorporation, at the lowered base *)
Definition rows_at_base {F}(s:state 64 F) bs arr:=block_receipt_rows s bs(block_key_address bs)arr.




(* a read-only callee keeps the rows *)



Definition name_in(names:list string)(f:mlstring):=existsb(fun k=>bool_decide(f=strlit k))names.




Definition row_readers:=name_in["htab_item";"u256_eq";"memeq"].



(* the residual for one body: every writer callee reached from it keeps the lowered-base rows *)






(* the merge step (M) of incorporation_rows_at_base, from its writer callees *)



(* the builder step (B), through the update_builder_from_tx call *)
End Qz19c5.

Module Qz19c6.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qzf Qzd.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import finite_map.
Import string.
Import mlstring.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Import Qz19c0 Qz1865 Qza0c Qz81e.
Import Qz1513 Qz7b0 Qz1866 Qz7b1.
Import Qza1 Qza2 Qz19c4.
Import Qz19c5 Qz145a Qzf0f Qz80b Qz819 Qzc45 Qz84d Qza01 Qz1bd Qz9b Qz96 Qz848 Qza12 Qz19bb Qz1839 Qzb Qz1d0 Qzc7 Qz7f8 Qz7f7 Qz7b2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma block_record_offsets spec:List.In spec(block_rows++[account_index_table]) ->record_offset spec+8<=80.
Proof.
intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H.
Qed.

(* block rows bound at the same slots in two states have the same table addresses *)
Lemma aligned_rows {F}(s t:state 64 F) bs specs xs items:
(forall spec,List.In spec specs ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
List.Forall2(represents_block_row t bs)specs xs ->List.Forall2(represents_block_row s bs)specs items ->
forall q,List.In q xs ->exists i,List.In i items /\table_address i=table_address q.
Proof.
intros Same X;revert Same items;induction X as[|spec x specs' xs' Rx X IH];intros Same items Y q Inq;[contradiction|].
inversion Y as[|sp i sps items' Ri Y' E1 E2];subst.
destruct Inq as[<-|Inq].
- exists i;split;[left;reflexivity|].
destruct Rx as((_ & Gx) & _);destruct Ri as((_ & Gi) & _).
rewrite(Same spec(or_introl eq_refl))in Gx;rewrite Gx in Gi;injection Gi as E;exact(eq_sym E).
- destruct(IH(fun sp I=>Same sp(or_intror I))items' Y' q Inq)as(j & Ij & E);exists j;split;[right;exact Ij|exact E].
Qed.

(* one htab_set on a grouped table keeps the lowered-base block-row separation, when every group
   member avoids the lowered-base interval and the block record is an owned region *)






(* htab_union_into: only htab_item (read-only) and htab_set *)



(* the merge writer obligation, reduced to the htab_set calls reached from the merge entry (directly
   or inside htab_union_into), htab_new and htab_get *)
End Qz19c6.

Module Qz19c7.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qzf Qzd.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import finite_map.
Import string.
Import mlstring.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Import Qz19c0 Qz1865 Qza0c Qz81e.
Import Qz1513 Qz7b0 Qz1866 Qz7b1.
Import Qza1 Qza2 Qz19c4.
Import Qz19c5 Qz145a Qzf0f Qz80b Qz819 Qzc45 Qz84d Qza01 Qz1bd Qz9b Qz96 Qz848 Qza12 Qz19bb Qz1839 Qzb Qz1d0 Qzc7 Qz7f8 Qz7f7 Qz7b2.
Import alignment.
Import Qz19c6 Qz15d7 Qz15d9 Qzd81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma reusable_group_with_gap {F}(s:state 64 F) hp owns(G:word 64->N->Prop) rows:
reusable_instance_group s hp(fun b n=>owns b n \/G b n)rows <->reusable_instance_group s hp owns rows /\(forall r,List.In r rows ->apart_from G r).
Proof.
split.
- intros(Items & Pairs);split;[split;[|exact Pairs]|].
+ intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|intros b n c k O S;exact(A b n c k(or_introl O)S)].
+ intros r In b n c k Gb S;exact(proj2(Items r In) b n c k(or_intror Gb)S).
- intros((Items & Pairs) & Gap);split;[|exact Pairs].
intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|].
intros b n c k[O|Gb]S;[exact(A b n c k O S)|exact(Gap r In b n c k Gb S)].
Qed.

(* the reusable-group insert keeps any region its members avoid, when the region lies below hp *)
Theorem reusable_insert_keeps_gap {F}(s t:state 64 F)hp owns(G:word 64->N->Prop) r rows key value ret:
instance_ready s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q(r::rows) ->apart_from G q) ->
(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\instance_ready t stop(replace_arrays r new) /\
reusable_instance_group t stop owns(replace_arrays r new::rows) /\(forall q,List.In q(replace_arrays r new::rows) ->apart_from G q) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Ready Grp Gap Different Bounds GBounds Query Fit H Ah Hi M T K V Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Grp':reusable_instance_group s hp owns'(r::rows))by exact(proj2(reusable_group_with_gap s hp owns G _)(conj Grp Gap)).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
assert(Query':forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns' rows b n /\contained_word b n cell).
{ intros cell Q;destruct(Query cell Q)as(b & n & Os & C);exists b,n;split;[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C]. }
destruct(insert_block_row_with_reusable_peers s t hp owns' r rows key value ret Ready Grp' Different Bounds' Query' Fit H Ah Hi M T K V Run)
as(stop & new & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(reusable_group_with_gap t stop owns G _)Grp2)as(G1 & G2).
exists stop,new;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n a Os C;apply(Frame b n a);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

(* a whole htab_union_into into dst keeps a region all members avoid (block_union_returns over owns plus the region) *)
Theorem union_keeps_gap {F}(initial start t:state 64 F)hp owns(G:word 64->N->Prop) dst rows src rv:
mapped initial ->reached Qz15.entry_call initial(function_body guestFn_htab_union_into)start ->
has_word start(strlit "src")(table_address src) ->has_word start(strlit "dst")(table_address dst) ->
List.In src rows ->table_bytes src=table_bytes dst ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready start hp dst ->
reusable_instance_group start hp owns(dst::rows) ->(forall q,List.In q(dst::rows) ->apart_from G q) ->
evaluate(function_body guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
exists h a,heap_ptr_at t h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
(replace_arrays dst a=dst \/w2n hp<=w2n(array_keys a)) /\instance_ready t h(replace_arrays dst a) /\
reusable_instance_group t h owns(replace_arrays dst a::rows) /\(forall q,List.In q(replace_arrays dst a::rows) ->apart_from G q) /\
forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory start x.
Proof.
intros M Root Src Dst Peer Width Unique Bounds GBounds H Ah Hi Ready Grp Gap Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
destruct(block_union_returns initial start hp owns' dst rows src M Root Src Dst Peer Width Unique Bounds' t rv H Ah Hi Ready
(proj2(reusable_group_with_gap start hp owns G _)(conj Grp Gap)) Run)
as(h & a & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(reusable_group_with_gap t h owns G _)Grp2)as(G1 & G2).
exists h,a;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n x Os C;apply(Frame b n x);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

(* the lowered-base rows from a reusable group containing the block rows, all avoiding the interval *)
Theorem rows_from_reusable_group {F}(s0 t:state 64 F) stop owns bs arr items members:
let G:=fun(b:word 64)(n:N)=>b=block_key_address bs /\n=receipt_region_size(block_key_address bs)arr in
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s0 bs(record_offset spec)) ->
List.Forall2(represents_block_row s0 bs)(block_rows++[account_index_table])items ->
(forall i,List.In i items ->exists m,List.In m members /\table_address m=table_address i) ->
reusable_instance_group t stop owns members ->(forall q,List.In q members ->apart_from G q) ->
rows_at_base t bs arr.
Proof.
intros G Same Bind0 Cover Grp Gap hp' xs BindT ReadyT q Inq c k Seg.
destruct(aligned_rows s0 t bs _ xs items Same BindT Bind0 q Inq)as(i & Ii & Ai).
destruct(Cover i Ii)as(m & Im & Am).
assert(Eq:q=m).
{ apply(reusable_address_unique t hp' stop q m(fresh_instance_is_reusable t hp' q(ReadyT q Inq))(proj1(proj1 Grp m Im)));congruence. }
subst q;exact(Gap m Im _ _ c k(conj eq_refl eq_refl)Seg).
Qed.

Import Qz505 Qz19c4 Qz19c5.



(* htab_get is an arithmetic reader (htab_find_leaf's Break included), so it keeps the rows *)



(* merge_writer_rows with the htab_get case discharged *)
End Qz19c7.

Module Qz19c8.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qzf Qzd.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import finite_map.
Import string.
Import mlstring.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Import Qz19c0 Qz1865 Qza0c Qz81e.
Import Qz1513 Qz7b0 Qz1866 Qz7b1.
Import Qza1 Qza2 Qz19c4.
Import Qz19c5 Qz145a Qzf0f Qz80b Qz819 Qzc45 Qz84d Qza01 Qz1bd Qz9b Qz96 Qz848 Qza12 Qz19bb Qz1839 Qzb Qz1d0 Qzc7 Qz7f8 Qz7f7 Qz7b2.
Import alignment.
Import Qz19c6 Qz15d7 Qz15d9 Qzd81.
Import Qz505 Qz19c4 Qz19c5.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc.
Import Qz7fd Qz802.
Import Qz12c Qz1bd.

Import Qz822 Qz7f2 Qz22.
Import Qz83a Qz819 Qz80b Qz82b.
Import Qz823.
Import Qz9a4 Qz839 Qz9a6 Qz7fb Qz7f1 Qz846 Qz545 Qzc4 Qz202.
Import Qz1cb.
Import Qz19c7 Qz9a7 Qzd7b Qz15cf Qz172d Qz89e Qz257 Qz9af Qz9fa Qz19c6 Qzc42 Qza0c Qza12 Qz84d Qz848 Qz351 Qz1d0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Definition merge_gap(bs arr:word 64)(b:word 64)(n:N):Prop:=b=block_key_address bs /\ n=receipt_region_size(block_key_address bs)arr.
Definition ts_keepers f:=negb(existsb(fun k=>bool_decide(f=strlit k))["state_init";"state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";
"process_general_purpose_requests";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example union_keeps_records:
forallb(Qz257.entry_ok(strlit "ts")ts_keepers)(functions guestAst)=true /\
keeps_key(strlit "ts")ts_keepers union_body=true /\keeps_key(strlit "bs")after_init_name union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma tx_record_offsets spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H. Qed.

(* the merge prefix state: block rows (insertion-ready) and other grouped tables, all apart from the
   lowered interval, with the block and transaction records owned *)
Definition top_state {F}(s:state 64 F) hp owns bs ts arr old others:=
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
(forall spec,List.In spec tx_rows ->exists q,List.In q others /\represents_block_row s ts spec q) /\
(forall r,List.In r old ->instance_ready s hp r) /\
reusable_instance_group s hp owns(old++others) /\List.NoDup(map table_address(old++others)) /\
(forall q,List.In q(old++others) ->apart_from(merge_gap bs arr)q) /\
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
88<=w2n(block_key_address bs) /\w2n(block_key_address bs)+24<=w2n arr+128 /\w2n arr+128<=w2n hp /\
owns bs 80 /\owns ts 72.

Definition same_shape(x y:table_instance):=Qza12.table_address x=Qza12.table_address y /\table_bytes x=table_bytes y /\Qza12.table_stride x=Qza12.table_stride y.
Lemma shape_rows {F}(s t:state 64 F) base specs xs ys:
(forall spec,List.In spec specs ->memaddrs t(base+n2w(record_offset spec))%w=memaddrs s(base+n2w(record_offset spec))%w /\
gas_cell t base(record_offset spec)=gas_cell s base(record_offset spec)) ->
List.Forall2(represents_block_row s base)specs xs ->List.Forall2 same_shape xs ys ->List.Forall2(represents_block_row t base)specs ys.
Proof.
intros Same X;revert ys Same;induction X as[|spec x specs' xs' Rx X IH];intros ys Same Y;inversion Y as[|x' y xs'' ys' Sh Y' E1 E2];subst;constructor.
- destruct(Same spec(or_introl eq_refl))as(D & G);destruct Rx as((Dx & Gx) & Bx & Sx);destruct Sh as(A & B & C).
split;[split;[rewrite D;exact Dx|rewrite G,<-A;exact Gx]|split;[rewrite <-B;exact Bx|rewrite <-C;exact Sx]].
- exact(IH ys'(fun sp I=>Same sp(or_intror I))Y').
Qed.
Lemma same_shape_refl l:List.Forall2 same_shape l l.
Proof. induction l;constructor;[repeat split|exact IHl]. Qed.

Theorem top_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached Qz15.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
top_state s hp owns bs ts arr old others ->evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(row_binding_member s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(direct_union_return s t off bs ts(table_address src)(table_address dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached Qz15.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst).
{ change(instance_ready(state_frame en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:table_bytes src=table_bytes dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & ByteR & _).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++replace_arrays dst a::post).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
exists h,old';split;[lia|].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ (pre++dst::post) old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:instance_ready s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Definition five_unions:=[seq_second;seq_second;seq_second;seq_second;seq_second].

Lemma union_entry {F}(initial s u:state 64 F) off tail(r:prog 64):
reached Qz15.entry_call initial(Seq(direct_union off)tail)s ->child_run(Seq(direct_union off)tail)s r u ->
r=tail ->tail<>direct_union off ->reached Qz15.entry_call initial(direct_union off)s /\evaluate(direct_union off,s)=(None,u).
Proof.
intros At E -> Ne;split;[eapply reached_child;[exact At|apply seq_left_run]|].
inversion E;subst;first[assumption|exfalso;apply Ne;congruence|exfalso;apply Ne;reflexivity].
Qed.

(* the five top-level unions of merge_tx_into_block keep top_state *)
Theorem top_unions {F}(initial x y:state 64 F) hp owns bs ts arr old others:
mapped initial ->reached Qz15.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->
exists h old',w2n hp<=w2n h /\top_state y h owns bs ts arr old' others.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right direct_union_order]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(union_entry initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(top_union_step initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T0 R1)as(h1 & o1 & L1 & T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(union_entry initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(top_union_step initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T1 R2)as(h2 & o2 & L2 & T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(union_entry initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(top_union_step initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T2 R3)as(h3 & o3 & L3 & T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(union_entry initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(top_union_step initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T3 R4)as(h4 & o4 & L4 & T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(union_entry initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(top_union_step initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T4 R5)as(h5 & o5 & L5 & T5).
exists h5,o5;split;[lia|exact T5].
Qed.

Import Qz7f8 Qz754 Qz2c1 Qz8a Qz7f7 Qza0 Qz171.
(* the storage loop of merge_tx_into_block, after the five unions *)
Definition dec_body(p:prog 64):prog 64:=match p with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition storage_seq:=dec_body(dec_body(dec_body(dec_body after_direct_unions))).
Definition storage_loop:prog 64:=match storage_seq with Seq w _=>w|_=>panLang.Skip end.
Definition storage_exit:prog 64:=match storage_seq with Seq _ r=>r|_=>panLang.Skip end.
Definition storage_body:prog 64:=match storage_loop with While _ b=>b|_=>panLang.Skip end.
Definition storage_guard:exp 64:=match storage_loop with While g _=>g|_=>panLang.Const(n2w 0) end.
Example storage_shapes:
(exists k e q,after_direct_unions=Dec k One e q /\(exists k2 e2 q2,q=Dec k2 One e2 q2 /\(exists k3 e3 q3,q2=Dec k3 One e3 q3 /\
(exists k4 e4,q3=Dec k4 One e4 storage_seq)))) /\
storage_seq=Seq storage_loop storage_exit /\storage_loop=While storage_guard storage_body /\
storage_exit=panLang.Return(panLang.Const(n2w 0)).
Proof. vm_compute;repeat split;repeat eexists;reflexivity. Qed.

(* a state-frame property preserved by every reached iteration body holds from after_direct_unions to
   the merge return *)
Theorem storage_loop_frame {F}(root:prog 64)(start y z:state 64 F)(P:state 64 F->Prop) ret:
code start=guest_table ->reached root start after_direct_unions y ->
normal_frame root start P storage_body ->P(state_frame y) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->P(state_frame z).
Proof.
intros C R Body Py Run.
destruct storage_shapes as((k1 & e1 & q1 & S1 & k2 & e2 & q2 & S2 & k3 & e3 & q3 & S3 & k4 & e4 & S4) & Sq & Sl & Se).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & _ & _ & R1 & E1 & ->).
rewrite S2 in R1,E1.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & _ & _ & R2 & E2 & ->).
rewrite S3 in R2,E2.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
rewrite S4 in R3,E3.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop(set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))
by(eapply reached_child;[exact R4|apply seq_left_run]).
pose proof(normal_frame_loop root start P storage_guard storage_body Body)as LoopFrame;rewrite <-Sl in LoopFrame.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P(state_frame u));exact(LoopFrame _ _ _ RL Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ RL Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Import Qz82b Qz50f.
(* the storage-loop invariant: top_state, and every value stored in the block storage outer table
   (bs+32) and in the transaction storage outer table (ts+32) is the address of a grouped table *)
Definition member_value(others:list table_instance)(v:word 64):=exists q,List.In q others /\Qza12.table_address q=v.
Definition storage_inv {F} owns bs ts arr(s:state 64 F):=exists h old others,top_state s h owns bs ts arr old others /\
(exists bouter,gas_cell s bs 32=panSem.Word bouter /\outer_values s bouter(member_value others)) /\
(exists outer,gas_cell s ts 32=panSem.Word outer /\outer_values s outer(member_value others)).

(* the loop predicate: some state with the same frame satisfies the invariant (the table predicates
   are not invariant under clock and locals by conversion) *)
Definition storage_frame_inv {F} owns bs ts arr(s:state 64 F):=exists x,state_frame x=state_frame s /\storage_inv owns bs ts arr x.

Lemma top_state_rows {F}(s:state 64 F) h owns bs ts arr old others:
top_state s h owns bs ts arr old others ->rows_at_base s bs arr.
Proof.
intros(_ & _ & _ & _ & _ & Bind & _ & _ & Grp & _ & Gap & _).
apply(rows_from_reusable_group s s h owns bs arr old(old++others)(fun _ _=>eq_refl)Bind).
- intros i I;exists i;split;[apply List.in_or_app;left;exact I|reflexivity].
- exact Grp.
- exact Gap.
Qed.

(* merge_tx_into_block keeps the lowered-base rows: the five unions, then the storage loop under the
   explicit outer-value seed and the per-iteration obligation *)
Theorem merge_rows {F}(initial x y z:state 64 F) hp owns bs ts arr old others ret:
mapped initial ->reached Qz15.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->
(forall h old' others',top_state y h owns bs ts arr old' others' ->
(exists bouter,gas_cell y bs 32=panSem.Word bouter /\outer_values y bouter(member_value others')) /\
(exists outer,gas_cell y ts 32=panSem.Word outer /\outer_values y outer(member_value others'))) ->
normal_frame(function_body guestFn_merge_tx_into_block)x(storage_frame_inv owns bs ts arr)storage_body ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->rows_at_base z bs arr.
Proof.
intros M At Route T0 Seed Iter Run.
destruct(top_unions initial x y hp owns bs ts arr old others M At Route T0)as(h & old' & _ & Ty).
assert(Iy:storage_frame_inv owns bs ts arr(state_frame y)).
{ exists y;split;[reflexivity|exists h,old',others;split;[exact Ty|exact(Seed h old' others Ty)]]. }
pose proof(storage_loop_frame _ x y z _ ret(path_code _ _ (proj1 M) _ _ At)(route_reaches _ _ _ _ _ Route)Iter Iy Run)as(w & Fw & h' & o & ot & Tw & _).
apply(represented_rows_frame w z bs _ (eq_sym Fw)).
exact(top_state_rows w h' owns bs ts arr o ot Tw).
Qed.
End Qz19c8.

Module Qz19c9.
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
Import Qz1764 Qz1768 Qz1769 Qz1562 Qz1480.
Import Qz176a Qz176b Qz15af.
Theorem scan_vector_word_frame {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
runtime_tables_owning u bs tx msg fence first owns ->runtime_catalog_apart_from_packet u bs pl rows n bo arr tx log buf pivot dir floor packet bytes ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
(forall cell,104<=w2n cell ->w2n cell+8<=floor ->memory z cell=memory u cell) /\ scan_table_descriptor_words u z tx.
Proof.
intros M Base Root Target Look Build Scan At Run Tables Cat Rx Capture Retained.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
assert(Keep:forall cell,((104<=w2n cell /\w2n cell+8<=floor) \/account_header_field u tx cell) ->memory z cell=memory u cell).
{ intros cell Choice;refine(growing_vector_input_word start en b u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Names Look Build Here Run Tables _ Operand).
destruct Choice as[(Low & End)|Header];[exact(packet_catalog_at_earlier_word u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Low End)|exact(packet_catalog_for_account_header u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Header)]. }
split;[intros cell Low End;apply Keep;auto|split].
- unfold gas_cell;apply Keep;right;left;reflexivity.
- intros aw off0 off Occ;unfold gas_cell;apply Keep;right;right;exists aw,off;auto.
Qed.
End Qz19c9.

Module Qz19ca.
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
Definition account_scan_remaining_calls:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=listed_builder_call account_scan_remaining_calls f || listed_builder_call(map fst account_vector_targets) f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>listed_builder_call scan_readers f ||account_scan_writer f)account_scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz19ca.

Module Qz19cb.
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
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1764 Qz1768 Qz1769 Qz1562 Qz1480.
Import Qz176a Qz176b Qz15af.
Import Qz18cb Qz18e3 Qz1773 Qz1770 Qz1547 Qz13fc Qz176c Qz257 Qz1459 Qz176e Qz1569 Qz1509.
Theorem scan_vector_index_separation {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
registered_scan_tables u bs pl rows n bo arr tx log buf pivot dir floor packet bytes msg fence first owns ->index_message_separation u msg ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
index_message_separation z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Init Stable Rx Capture Retained.
pose proof(proj1 Init)as Tables.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
destruct Init as(_ & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Tables as(h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More).
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones Tr G Sep Operand)as Addr.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(lia) Addr)
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(R:forall q,List.In q ws ->reusable_instance_ready u hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_memory_frame u z msg hp top index ws Stable H ltac:(lia)(proj1 Grow) Name (run_keeps_key _ _ vector_index_closed (cmd,u) Code Key _ _ Run) Ready Warm R Dom Byte _ _ _).
- intros a C;exact(Keep msg 176 a(proj1 Heat)C).
- intros p k a Seg C;exact(Keep p k a(Safe p k Seg)C).
- intros r I p k a Seg C;exact(Keep p k a(catalog_bound_warm_rows u hp parts records zones msg Heat ws Warm R r I p k Seg)C).
Qed.
End Qz19cb.

Module Qz19cc.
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
Import Qz1210 Qz1569 Qz18cb Qz257 Qz176f.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18cd Qz18cc Qzd8d.
Import Qz18cb.
Lemma index_separation_same_frame {F}(s t:state 64 F)msg:
state_frame t=state_frame s ->index_message_separation s msg ->index_message_separation t msg.
Proof.
intros Frame S hp ix H N R b k Seg.
assert(To:forall h r,instance_ready t h r ->instance_ready s h r).
{ intros h r (L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame t s h h _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl _ _ _);
[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))]. }
assert(B:heap_ptr_at s hp)by(change(heap_ptr_at(state_frame s)hp);rewrite <-Frame;exact H).
assert(G:FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)))by(change(FLOOKUP(globals(state_frame s))(builder_index_name false)=Some(ValWord(table_address ix)));rewrite <-Frame;exact N).
destruct(S hp ix B G (To _ _ R) b k Seg)as(M & A);split;[exact M|].
intros warm r p len Bind I (L & W & Wide & Live) Piece.
apply(A warm r p len);[|exact I| |exact Piece].
- change(List.Forall2(represents_block_row(state_frame s)msg)message_access_rows warm);rewrite <-Frame;exact Bind.
- split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame t s hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl _ _ _);
[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))].
Qed.
End Qz19cc.

Module Qz19cd.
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

Definition registered_scan_with {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 ->(word 64->N->Prop)->(word 64->Prop)->list_zones->Prop):=
runtime_tables_owning s bs tx msg fence first owns /\packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s hp parts records zones msg) /\extra hp parts records zones).
Lemma registered_scan_with_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & _) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 18(split;[assumption|]);exact IX.
Qed.
End Qz19cd.

Module Qz19ce.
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
Theorem reserved_tables_across_layout_frame {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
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
End Qz19ce.

Module Qz19cf.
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
Import Qz19cd.
Definition read_covered_scan {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (X:word 64->N->Prop):=
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>forall b len,directory_read_piece s hp dir parts records zones b len ->X b len:Prop).
Lemma cover_current_directory {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (X:word 64->N->Prop) hp:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
heap_ptr_at s hp ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->X b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(T & h & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & Heat & IX) Ptr Cover.
unfold heap_ptr_at in A,Ptr;rewrite Ptr in A;injection A as <-.
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat(Cover _ _ _ B))|exact IX].
Qed.

Theorem registered_scan_keeps_read_cover {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp top (owns X:word 64->N->Prop):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X.
Proof.
intros M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX) H Stop Al Span Cover IxCover G Dom Byte Keep.
destruct Heat0 as(Packet & Heat).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg ((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] W;apply Read;unfold lookup_layout_cell;tauto. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a Word;exact(Keep b k a (DirCover b k Piece)Word). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg) Word). }
assert(HeatT:catalog_warm_rows t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
- split;[exact(conj Packet HeatT)|].
intros b len Piece;apply DirCover;apply(directory_read_piece_origin s t hp top dir parts parts records zones Dir);[|exact Piece].
intros b0 k Q a C;exact(Keep b0 k a (DirCover b0 k Q) C).
Qed.
End Qz19cf.

Module Qz19d0.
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
Import Qz848 Qz176a Qz18e3 Qz18cb.
Theorem scan_descriptor_owned_frame {F}(s t:state 64 F)bs tx msg fence first owns X:
runtime_tables_owning s bs tx msg fence first owns ->covers_runtime_lookup s bs tx msg owns X ->
(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->scan_table_descriptor_words s t tx.
Proof.
intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & Block & Rows & Warm & Group & _) Cover Keep.
assert(Read:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Rows Warm Group a C)as(b & n & O & W);exact(Keep b n a O W). }
split;[unfold gas_cell;apply Read;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(gas_cell s tx 16=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold gas_cell;apply Read;right;right;right;exists q,(table_address q),88;split;[exact Member|split;[exact Seg|]].
assert(off+8<=88)by(cbn in I;lia);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem registered_separation_owned_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp (top:word 64) X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->heap_ptr_at s hp ->w2n hp<=w2n top ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->index_message_separation t msg.
Proof.
intros owns (Rt & h & parts & records & zones & old & fresh & index & Ph & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Rest) S H Grow Nt Dom Byte Cover Ix Keep.
destruct Rt as(h0 & os & fs & ws & P0 & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & More).
unfold heap_ptr_at in H,Ph,P0;rewrite H in Ph,P0;injection Ph as <-;injection P0 as <-.
assert(Read:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Br Trow Warm Gr a C)as(b & k & O & W);exact(Keep b k a O W). }
refine(index_separation_memory_frame s t msg hp top index ws S H ltac:(lia) Grow Name Nt Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a W;apply Read;right;right;left;exact W.
- intros b k a Seg W;apply(Keep b k a(Ix index Name Ready b k Seg)W).
- intros r I b k a Seg W;apply Read;right;right;right;exists r,b,k;exact(conj(in_or_app _ _ _ (or_intror I))(conj Seg W)).
Qed.
End Qz19d0.

Module Qz19d1.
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
Theorem block_set_scan_field_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
List.In spec(block_rows++[account_index_table]) ->gas_cell s bs(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros base owns InSpec Field T K V M Tables Run.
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
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(gas_cell s tx 16=Word(table_address r))in Other;rewrite Other in Aw;injection Aw as <-.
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
End Qz19d1.

Module Qz19d2.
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
Import Qz19d1 Qz176a.
Definition index_scan_word (owns:word 64->N->Prop)(lo:N)(bs arr buf a:word 64):=
lo<=w2n a /\88<=w2n a /\(w2n a+8<=w2n bs \/w2n a+8<=w2n arr+128) /\
(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) /\exists b k,owns b k /\contained_word b k a.
Definition index_scan_observations {F}(s t:state 64 F)tx (wanted:word 64->Prop):=
scan_table_descriptor_words s t tx /\forall a,wanted a ->memory t a=memory s a.
Lemma scan_observations_same_frame {F}(s t:state 64 F)tx wanted:
state_frame t=state_frame s ->index_scan_observations s t tx wanted.
Proof.
intros E;split;[split|];[exact(f_equal(fun z=>gas_cell z tx 16)E)|intros q _ off _;exact(f_equal(fun z=>gas_cell z q off)E)|intros a _;exact(f_equal(fun z=>memory z a)E)].
Qed.
Lemma scan_observations_trans {F}(s u t:state 64 F)tx wanted:
index_scan_observations s u tx wanted ->index_scan_observations u t tx wanted ->index_scan_observations s t tx wanted.
Proof.
intros((A & B) & W)((C & D) & V);split;[split|];[exact(eq_trans C A)|intros q Q off I;exact(eq_trans(D q(eq_trans A Q)off I)(B q Q off I))|intros a I;exact(eq_trans(V a I)(W a I))].
Qed.
End Qz19d2.

Module Qz19d3.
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
Theorem storage_allocation_runtime {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
index_live_at hp buf X t /\runtime_tables_owning t bs tx msg fence first region /\owns_kept X s t.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run.
assert(Entry:index_live_at hp buf X s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Live)))).
destruct(live_alloc initial alloc_body s hp buf X M Base Root Bounds Away Buf End Align Low s t ret(reached_root _ _)K Entry Run)
as(Final & Words).
split;[exact Final|split;[|exact Words]].
destruct Final as(top & P & A & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
refine(reserved_tables_across_layout_frame s t bs tx msg fence first hp top region Tables H P A Grow
(run_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init)(alloc_body,s)C(proj1 storage_alloc_globals)_ _ Run)
(run_keeps_key _ _ (proj1 message_transaction_pointer)(alloc_body,s)C(proj2 storage_alloc_globals)_ _ Run) D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b & n & O & W);exact(Words b n a O W).
Qed.
End Qz19d3.

Module Qz19d4.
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
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qz257.entry_ok k builder_fill_member)(functions guestAst) &&keeps_key k builder_fill_member alloc_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz19d4.

Module Qz19d5.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
End Qz19d5.

Module Qz19d6.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz166a Qz99 Qz1669 Qz1666 Qz160e Qza12.
End Qz19d6.

Module Qz19d7.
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
Import Qz13f6 Qz1440.
Theorem storage_upsert_physical_frame {F}(s t:state 64 F)hp R out l idx frame ret:
storage_regions_inv s hp R out ->R l 24 ->mapped s ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return ret),t) ->
upsert_cell_result s t 40 frame ret.
Proof.
intros(Below & Data & Disj & Formed & Ro & H & Al & Limit) Rl M L I W Apart Run.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as(Vec & Used & Slots & Width & Before & Header & Buffer).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(Lb & Lw & Lh);destruct(Below data(slots*40)Rd)as(Db & Dw & Dh).
apply(builder_upsert_slot s t l data hp used slots 40 frame idx ret M H Limit L W I);[|exact Run].
split;[exact Vec|split;[exact Used|split;[exact Slots|split;[lia|split;[lia|]]]]].
intros a Cell;destruct(Apart a Cell)as(Old & Diff);split;[exact Old|split;[exact(Diff data(slots*40)Rd)|]].
intros off In ->;pose proof(Diff l 24 Rl)as D;assert(off<=16)by(cbn in In;lia).
rewrite frame_slot_offset in D by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz19d7.

Module Qz19d8.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz166a Qz99 Qz1669 Qz1666 Qz160e Qza12.
Import Qz147c Qz147b Qz3c6 Qz13f6 Qz248 Qz795 Qz7b2 Qzb1 Qz82b Qz1440 Qz13ec Qz1000 Qz1bd.


Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
Local Definition tail_member f:=existsb(fun k=>bool_decide(k=f))tail_names.
End Qz19d8.

Module Qz19d9.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz166a Qz99 Qz1669 Qz1666 Qz160e Qza12.
Import Qz147c Qz147b Qz3c6 Qz13f6 Qz248 Qz795 Qz7b2 Qzb1 Qz82b Qz1440 Qz13ec Qz1000 Qz1bd.
Import Qz7d2 Qz5d5 Qz5d6 Qz5d4 Qz7b4 Qz7db Qz19d7 Qz19d8 Qz1603 Qzf12 Qz14fd Qzd81 Qz13f3 Qz15d8.
Local Definition new_list_entry(p:prog 64):=match p with
|DecCall l One f [Const w] _=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24)
|_=>false end.
Local Example tail_floor_checks: output_tail_floor_check after_ensure=true /\
forallb(excluded_entry new_list_entry Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz19d9.

Module Qz19da.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19d5 Qz19d6 Qz19d9 Qz14fe Qz1446 Qz14fd Qz143c Qz3c6 Qz1666 Qza12 Qz257.
Definition directory_read_assertion {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones):heap_assertion.
Proof.
set(read:=fun a=>exists b n,directory_read_piece s hp tab parts records zones b n /\contained_word b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
End Qz19da.

Module Qz19db.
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
Import Qz160e Qzf12 Qz7f5 Qz382 Qz432 Qze35 Qzf26.



Import Qz1610.
Import Qz1661.
Open Scope N_scope.
Theorem storage_new_list_above {F} X(s0 s t:state 64 F) rows heap R out rv:
xgroup_inv X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "cap")(n2w 2) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,w2n heap+24<=w2n data /\rv=ValWord heap /\w2n heap<=w2n hp /\xgroup_inv X s0 t hp rows(new_list_regions R heap data)out /\
new_list_regions R heap data heap 24 /\(forall b len,R b len ->new_list_regions R heap data b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) M Floor Esz Cap Run.
destruct(xgroup_state_new_list X s0 s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data & hp & -> & Ht & Bnd & State' & Below' & Data' & Rh & Head & Al').
destruct(builder_list_birth s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia) ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2 & stop2 & _ & _ & _ & _ & New).
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[exact Head|];split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(new_list_disjoint R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> & _)|(_ & Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(fresh_list_keeps_cell s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite header_cells_word by hcw In;cbn in In;lia|exact Run].
Qed.
End Qz19db.

Module Qz19dc.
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
Import Qz160e Qz7f5 Qz382 Qz432 Qze35 Qzf26.



Import Qz1610.
Import Qz1661 Qz165f Qz817 Qz19db Qzf12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_miss_physical {F} X(s0 s u:state 64 F) rows rec0 r heap R out key base len:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qza12.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->(forall c k,instance_segments r c k ->segment_apart base len c k) ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,(forall a,contained_word base len a ->memory u a=memory s a) /\(forall b k,R1 b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Low Width End Diff Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(storage_new_list_above X s0 en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(FirstKeep:forall a,contained_word base len a ->memory w a=memory s a).
{ intros a C;destruct(proj2 Ie)as(_ & _ & _ & _ & _ & P & _ & Hi).
exact(fresh_list_keeps_cell en1 u4 heap _ a Me P Hi ltac:(unfold contained_word in C;lia) Body). }
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(xgroup_inv_insert_resident X s0 en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split.
- intros a C;transitivity(memory w a);[|exact(FirstKeep a C)].
destruct(proj2 Ie2)as(_ & _ & _ & _ & _ & P & _ & Hi).
destruct(proj1(proj1(proj1 Ie2)) rec0 r H0)as(_ & _ & (_ & Ready & _) & _).
apply(reusable_set_segment en2 z hp r key heap v (proj1 Ready) P Hi Me2 eq_refl eq_refl eq_refl Body2 base len a Low Width ltac:(lia));[|exact C].
apply(proj1(apart_as_segments(fun c k=>c=base /\k=len)r));[intros c k x n [-> ->] In;exact(Diff x n In)|auto].
- split;[intros b k [Old|[[-> _]|[-> _]]];auto;right;lia|].
split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
+ apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
+ exact Lw.
+ exact Ow.
Qed.
End Qz19dc.

Module Qz19dd.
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
Import Qz13f0 Qz8e Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz822 Qz1e3 Qz1a0 Qz9c Qzb0.
Import Qz13f6 Qzc41 Qz1e2 Qz1d0 Qz1dd.
Import list.
Import Qz1440 Qz4c7 Qzdf2.
Import Qz1441 Qz197.
Import Qz147b Qz1603 Qz19d7 Qz1661.
Theorem storage_upsert_payload_physical {F}(s t:state 64 F) hp R out l idx frame payload ret:
storage_regions_inv s hp R out ->R l 24 ->mapped s ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(storage_upsert,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Inv Part M L I Value Ty Apart Run a Own.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & body & ls & rt & slot & z & fin & Args & Look & Enter & Push & Post & Write & End & _).
change(extra.OPT_MMAP(eval s)[loc "l";Const(n2w 40);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,I in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Push with evaluate(_,?u)=_=>set(en:=u)in * end.
assert(Ie:storage_regions_inv en hp R out)by exact Inv.
destruct(storage_upsert_physical_frame en z hp R out l idx frame slot Ie Part M eq_refl eq_refl eq_refl Apart Push)as(ptr & -> & Fit & Keeps).
destruct(Keeps a Own)as(Away & Prior).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory fin a).
transitivity(memory z a);[|exact Prior].
eapply(store_u256_entry _ fin ptr (strlit "new_value") payload ret (bind_same _ _ _) _ Ty Fit Write a Away).
Unshelve. cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz19dd.

Module Qz19de.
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
Import Qz160e Qzf12 Qz7f5 Qz382 Qz432 Qze35 Qzf26.



Import Qz1610.
Import Qz1661 Qz165f Qz817 Qz19dc Qz19dd Qz1669 Qz147b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_lookup_physical_word {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret base len a:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qza12.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->contained_word base len a ->
(forall c k,instance_segments r c k ->segment_apart base len c k) ->(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(write_lookup,s)=(Some(panSem.Return ret),z) ->
memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I V Shp Rel Low Width End Cell Diff Apart Run.
assert(Old:w2n a+8<=w2n heap)by(unfold contained_word in Cell;lia).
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
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:state_frame s2=state_frame s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite local_after_set by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite local_after_set by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(returning_sequence write_choice write_upsert _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.Qz160c.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
- (* missing row *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:has_word s2(strlit "t")tab)by(unfold has_word;rewrite Os2 by discriminate;exact T).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word;rewrite Os2 by discriminate;exact K).
destruct(storage_miss_physical X s0 s2 u3 rows rec0 r heap R out key base len I2 H0 M2 T2 K2 Rel Low Width End Diff Choice)
as(stop1 & R1 & r1 & Kept & Fresh & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
transitivity(memory u3 a).
+ refine(storage_upsert_payload_physical u3 u2 stop1 R1 out heap idx (word_points_to a(memory s a)) nv ret (proj2 I3) Rh M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros x E;change(x=a)in E;subst x;split;[lia|intros b k B;destruct(Fresh b k B)as[P|P];[exact(Apart b k P)|left;lia]].
+ rewrite(Kept a Cell);exact(f_equal(fun st=>memory st a)F2).

- (* existing row: l := m.1 *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap rows R out)by(apply(xinv_frame X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply local_at_set).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
assert(Same:memory s3 a=memory s a)by exact(f_equal(fun st=>memory st a)F2).
transitivity(memory s3 a);[|exact Same].
refine(storage_upsert_payload_physical s3 u2 heap R out x idx (word_points_to a(memory s a)) nv ret (proj2 I3) Rx M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros y E;change(y=a)in E;subst y;exact(conj Old Apart).
Qed.
End Qz19de.

Module Qz19df.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz166a Qz99 Qz1669 Qz1666 Qz160e Qza12.
Import Qz19de.
Theorem storage_add_suffix_physical_word {F} X(s0 s t:state 64 F)hp rows R out ad r slot idx nv ret base len a:
mapped s ->xgroup_inv X s0 s hp rows R out ->rows ad r ->has_word s(strlit "ad")ad ->
has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->contained_word base len a ->
(forall c k,instance_segments r c k ->segment_apart base len c k) ->
(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Inv Hr Ad Slot Index Value Shape Query Low Width Bound Cell Diff Apart Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv & last & Read & Rest & ->).
pose proof Inv as(((Rows & _) & _ & Frozen) & _);destruct(Rows ad r Hr)as(Field & InDom & _).
cbn[ProofBatch0071.Qz160c.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as <-.
set(u:=set_var(strlit "t")(Val(Word(table_address r)))s)in *.
assert(Iu:xgroup_inv X s0 u hp rows R out)by exact(xinv_frame X s0 s u hp rows R out eq_refl Inv).
assert(T:has_word u(strlit "t")(table_address r))by(unfold u,has_word;apply local_at_set).
assert(K:has_word u(strlit "slot")slot)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Slot).
assert(I:has_word u(strlit "idx")idx)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite local_after_set by discriminate;exact Value).
pose proof(x_resident_any X s0 u hp rows R out ad r slot Iu Hr Query)as Key.
exact(storage_lookup_physical_word X s0 u last rows ad r hp R out slot idx nv ret base len a Iu Hr M T K I V Shape Key Low Width Bound Cell Diff Apart Rest).
Qed.
End Qz19df.

Module Qz19e0.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19d5 Qz19d6 Qz19d9 Qz14fe Qz1446 Qz14fd Qz143c Qz3c6 Qz1666 Qza12 Qz257.
Import Qz19da Qz19df.
End Qz19e0.

Module Qz19e1.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz2ef Qz143e Qz14bc Qz14bd Qz15 Qz80b Qz819.
Import Qz1445.
Import Qz1446 Qz14d4 Qz14d5 Qz14ea Qz143d Qz83a.
Import Qz14eb.
Import Qz14f6.
Theorem fill_catalog_private_floor {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,gas_cell t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(ensure_account_publish_frame s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(publish_table_key caller fin rv (proj1 Mc) Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Ms) Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(extend_builder_index s caller ad stop accounts 20 24 3 segments (fun _ p=>records p) In ltac:(lia) Dom (reached_byte_order _ _ _ _ At) eq_refl (or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own))) Before)as Index.
pose proof(fresh_private_account_lists caller (n2w 0) ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop (New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia)) ltac:(lia) L1 D1 L2 D2 L3 (proj1 D3))as(Lists & Range & Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(catalog_frame s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S) _).
intros b len x Own Cell;apply Before;unfold contained_word in Cell;specialize(Bounds b len Own);lia. }
pose proof(catalog_add_account caller ad stop segments records zones _ OldLists (fun b len Own=>proj2(proj2(Bounds b len Own))) ltac:(lia) Lists Range Apart)as Added.
assert(Wider:builder_index caller stop accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p)).
{ destruct Index as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(terminal_table_mono caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,with_builder_region segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len [B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(publish_account_property_frame caller fin ad stop accounts key rv (fun _ p=>added_record records ad p) (with_builder_region segments ad stop) Mc Hc
(account_publish_alignment start caller stop M Base (reached_trans _ _ _ _ _ _ Enter At) Hc) (proj2 D3) Floor AdC Tc Key Wider ltac:(intros;left;reflexivity) Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell]) Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
assert(Final:builder_segments_agree caller t (with_builder_region segments ad stop)).
{ intros b len x Own Cell;change(memory(state_frame t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(initial_list_segments l1 l2 l3 d1 d2 d3);split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. split.
+ exists l1;split.
* unfold gas_cell;rewrite(Final ad (w2n stop-w2n ad) _ (or_intror(conj eq_refl eq_refl))) by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tab1);lia);lia).
destruct(New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))as(_ & _ & Bal & _);exact(proj1(proj2(proj1 Bal))).
* intros [] b len [[-> _]|[-> _]];lia.
+ intros b len a OldSeg Cell;rewrite(Final b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qz19e1.

Module Qz19e2.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143e Qz14bc Qz143d Qz14bd Qz15 Qz80b Qz819.
Import Qz2ef Qz14be Qz14bf.
Import Qz14eb.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qz14cb Qz1445.
Import Qz1446 Qz14d4 Qz14ea Qz14d5 Qz14f6.
Import Qz19e1 Qz14f7.
Theorem allocate_catalog_private_floor {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,gas_cell t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply catalog_frame;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(fill_catalog_private_floor start entry fin ad tab1 accounts rv segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun _ p=>records p) Mem Dom Endian In) EntryCatalog Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & fresh & Ptr & Align & Size & Room & Next & Lists & NewRange & (l & Offset & FloorList) & Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Lists|lia| |auto|].
+ intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ intros b len x S C;change(memory(state_frame t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. split.
+ exists l;split;[change(gas_cell(state_frame t)ad 16=Word l);rewrite Exit;exact Offset|exact FloorList].
+ intros b len a OldSeg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qz19e2.

Module Qz19e3.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143e Qz14bc Qz143d Qz14bd Qz15 Qz80b Qz819.
Import Qz2ef Qz14be Qz14bf.
Import Qz14ca Qz14cc Qz1445 Qz14cd Qz14ce Qz1c.
Import Qz14d4 Qz14ea Qz14d5 Qz14f7.
Import Qz14eb.
Import Qz19e2 Qz14f8.
Definition private_catalog_creation {F}(s:state 64 F)ptr records zones (rs:word 64->Prop)(zs:list_zones):=
(forall p,rs p ->records p \/p=ptr) /\forall b len,catalog_regions rs zs b len ->
catalog_regions records zones b len \/exists l,gas_cell s ptr 16=Word l /\w2n l<=w2n b.
Theorem ensure_private_catalog_creation {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr /\directory_growth hp segments records zones more records' zones' /\private_catalog_creation t ptr records zones records' zones' /\builder_segments_agree s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp accounts 20 24 segments (fun _ p=>records p) In)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
destruct(account_lookup_paths s t accounts key ptr records Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,records,zones;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 segments (fun _ p=>records p));rewrite Fr;exact In|split].
+ eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+ split;[exact Member|split;[apply directory_growth_refl|]]. split;[split;intros;left;assumption|]. intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun _ p=>records p))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(allocate_catalog_private_floor start entry fin hp accounts key (ValWord ptr) segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result & end_fields & next & fresh & Ptr & Align & Size & Room & Next & Rows & NewRange & (l & Slot & ListBase) & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(added_record records hp),(added_zones zones hp fresh);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun _ p=>added_record records hp p));rewrite Exit;exact Next|split].
* eapply catalog_same_frame;[exact Exit|intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
* split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p [->|R];[right;lia|left;exact R]|apply region_transition_new_record;exact NewRange]]|]]. split.
-- split;[intros p [->|Old];tauto|].
intros b len (p & kind & A & Z);unfold added_zones in Z;destruct(decide(p=hp))as[->|N].
++ right;exists l;split;[change(gas_cell(state_frame t)hp 16=Word l);rewrite Exit;exact Slot|exact(ListBase kind b len Z)].
++ left;exists p,kind;destruct A as[Eq|Old];[congruence|auto].
-- intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qz19e3.

Module Qz19e4.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143e Qz14bc Qz143d Qz14bd Qz15 Qz80b Qz819.
Import Qz2ef Qz14be Qz14bf.
Import Qz14ca Qz14cc Qz1445 Qz14cd Qz14ce Qz1c.
Import Qz14d4 Qz14ea Qz14d5 Qz14f7.
Import Qz14f8.
Import Qz14eb.
Import Qz19e3.
Theorem catalog_directory_ensure_private {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_bal_ensure_account)s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\
(forall b len,segments b len ->more b len) /\builder_segments_agree s t segments /\directory_growth hp segments records zones more rs zs /\private_catalog_creation t ptr records zones rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros M Base Enter (H & Name & Floor & Bounds & Index & Lists) Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp tab 20 24 segments (fun _ p=>records p) Index)as(Layout & _).
pose proof(builder_root_floor s tab hp Ms Layout)as Low.
destruct(ensure_private_catalog_creation start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia) Name Key Index Lists Bounds Query Fit Run)
as(stop & more & rs & zs & Ptr & Align & Grow & Ext & Sized & Next & Post & Member & Progress & Private & Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|split;[exact Private|]]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_bal_ensure_account,s)(proj1 Ms) eq_refl _ _ Run);exact Name.
Qed.
End Qz19e4.

Module Qz19e5.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qza12 Qz12c Qz19e4 Qz19e3.
End Qz19e5.

Module Qz19e6.
Import Base Classical.
Import words.
Import panSem.
Import Qz14d4 Qz14eb Qz1445 Qz1446 Qz14fd Qz819 Qz12c.
Open Scope N_scope.

Definition private_directory_piece {F}(s:state 64 F)(records:word 64->Prop)(b:word 64) len:=
(records b /\len=40) \/exists ad kind,records ad /\gas_cell s ad(account_list_offset kind)=Word b /\len=24.

Theorem private_directory_growth_apart {F}(t:state 64 F)hp top tab parts records zones more rs zs (c:word 64) k:
directory_growth hp parts records zones more rs zs ->catalog_directory t top tab more rs zs ->
w2n c+k<=w2n hp ->(forall ad,records ad ->segment_apart ad 40 c k) ->
(forall b len,catalog_regions records zones b len ->segment_apart b len c k) ->
forall b len,private_directory_piece t rs b len ->segment_apart b len c k.
Proof.
intros(_ & GrowRecords & GrowZones) (_ & _ & _ & _ & _ & Lists) Below Recs Zones b len [(R & ->)|(ad & kind & R & Slot & ->)].
- destruct(GrowRecords b R)as[Old|New];[exact(Recs b Old)|right;lia].
- destruct(catalog_header_cover t top more rs zs ad kind b Lists R Slot)as(base & n & Region & Start & End).
destruct(GrowZones base n(ex_intro _ ad(ex_intro _ kind(conj R Region))))as[Old|Fresh];[|right;lia].
destruct(Zones base n Old);[left|right];lia.
Qed.
End Qz19e6.

Module Qz19e7.
Import Base Classical.
Import words.
Import panSem.
Import Qz1662 Qz14fc Qz1bd Qz1c0 Qz5be Qz81b Qz819 Qz81e Qz1a0 Qz9b Qzb Qz81f Qz818 Qz1b6 Qz12c.
Open Scope N_scope.

Theorem account_table_piece_apart {F}(s:state 64 F) hp tab P vals parts b n c k:
accounts_state s hp tab P vals ->directory_table_piece s hp tab 20 24 parts b n ->
P c k ->segment_apart b n c k.
Proof.
intros Ac (ks & ns & ord & pos & cap & Layout & Limit & Min & Count & _ & Piece) Owned.
assert(Use:forall keys nodes order p capacity,insertion_table_layout s tab keys nodes order p 20 24 capacity ->
gas_cell s tab 80=Word(n2w capacity) ->w2n order+(capacity+1)*8<=w2n hp ->
separated_segments P tab 24 keys nodes order capacity ->segment_apart b n c k).
{ intros keys nodes order p capacity Other Read Bound Sep.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Other as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite Keys in Keys';injection Keys' as <-;rewrite Nodes in Nodes';injection Nodes' as <-;rewrite Order in Order';injection Order' as <-.
rewrite Count in Read;injection Read as Eq;rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);lia);subst capacity.
destruct(Sep c k Owned)as(T & K & N' & O).
destruct Piece as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold segment_apart in *;tauto. }
destruct Ac as[(keys & nodes & order & half & Ly & Head & _ & _ & _ & _ & _ & End & Sep)|
((keys & nodes & order & half & p & next & Sep & ((Ly & Head) & _) & _ & _ & _ & _ & _ & _ & End) & _)].
- exact(Use _ _ _ _ _ Ly (proj2(Head 80(n2w(2*half)) ltac:(auto))) End Sep).
- exact(Use _ _ _ _ _ Ly (proj2(Head 80(n2w(2*half)) ltac:(auto))) End Sep).
Qed.

Import Qz1665 Qza12 Qz1446 Qz14fd.
Theorem storage_directory_pieces_apart {F}(s:state 64 F)hp tab registry R X parts records zones rec r:
accounts_inv s hp tab registry R X ->registry rec r ->
(forall b len,(records b /\len=40 \/exists ad kind,records ad /\gas_cell s ad(account_list_offset kind)=Word b /\len=24) ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k)) ->
forall b len,directory_read_piece s hp tab parts records zones b len ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k).
Proof.
intros(_ & _ & Accounts) Row Other b len [Table|Memory];[|exact(Other b len Memory)].
split;intros c k Owned;apply(account_table_piece_apart s hp tab (prot_regions registry R X)(acc_vals registry) parts b len c k Accounts Table).
- right;right;exists rec,r;exact(conj Row(or_introl Owned)).
- left;exact Owned.
Qed.
End Qz19e7.

Module Qz19e8.
Import Base Classical.
Import words.
Import panSem.
Import Qz14d4 Qz14eb Qz1445 Qz1446 Qz14fd Qz819 Qz12c Qz19e3 Qz19e6 Qza12 Qz1661 Qz19e7 Qz1665 Qz160e Qze32 Qze6a Qze00.

Open Scope N_scope.
Definition private_storage_apart (registry:word 64->table_instance->Prop) (R:word 64->N->Prop) records zones:=
forall c k,R c k \/(exists p r,registry p r /\instance_segments r c k) ->
(forall ad,records ad ->segment_apart ad 40 c k) /\forall b len,catalog_regions records zones b len ->segment_apart b len c k.

Theorem ensured_storage_separation {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr r:
xgroup_inv X origin s hp rows R out ->catalog_directory s hp tab parts records zones ->
accounts_inv u h tab nextrows R X ->nextrows ptr r ->catalog_directory u h tab more rs zs ->
(rows ptr r \/exists l,ptr=hp /\gas_cell u ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
directory_growth hp parts records zones more rs zs ->private_catalog_creation u ptr records zones rs zs ->
private_storage_apart rows R records zones ->forall b len,directory_read_piece u h tab more rs zs b len ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k).
Proof.
intros Group Cat Accounts Row Current Origin Grow (Created & NewZones) Apart.
refine(storage_directory_pieces_apart u h tab nextrows R X more rs zs ptr r Accounts Row _).
intros b len Private.
assert(Old:forall c k,w2n c+k<=w2n hp ->(R c k \/exists p q,rows p q /\instance_segments q c k) ->segment_apart b len c k).
{ intros c k End Member;destruct(Apart c k Member)as(Rec & Zones).
exact(private_directory_growth_apart u hp h tab parts records zones more rs zs c k Grow Current End Rec Zones b len Private). }
split.
- intros c k Seg;destruct Origin as[Existing|(l & -> & Offset & Extent)].
+ apply Old;[|right;exists ptr,r;auto].
destruct(proj1(proj1(proj1 Group))ptr r Existing)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(row_segment_bounds s hp r c k Ready Seg))).
+ destruct(Extent c k Seg)as(Low & High);destruct Cat as(_ & _ & _ & Bounds & _ & Catalog).
destruct Catalog as[Lists Recs Coverage RecordApart ListApart Limit].
destruct Private as[(Member & ->)|(ad & kind & Member & Slot & ->)].
* destruct(Created b Member)as[Was| ->];[|left;exact Low].
destruct(Recs b Was)as(v & n & O & Start & End);specialize(Bounds v n O);left;lia.
* destruct(catalog_header_cover u h more rs zs ad kind b (proj2(proj2(proj2(proj2(proj2 Current))))) Member Slot)as(v & n & Zone & Start & End).
destruct(NewZones v n(ex_intro _ ad(ex_intro _ kind(conj Member Zone))))as[(q & j & Src & Z)|(l' & Observed & Floor)].
-- specialize(Limit q j v n Src Z);left;lia.
-- rewrite Offset in Observed;injection Observed as <-;right;lia.
- intros c k L;apply Old;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|left;exact L].
Qed.
End Qz19e8.

Module Qz19e9.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19d5 Qz19d6 Qz19d9 Qz14fe Qz1446 Qz14fd Qz143c Qz3c6 Qz1666 Qza12 Qz257.
Import Qz19da Qz19df.
Import Qz19e5 Qz19e8.
End Qz19e9.

Module Qz19ea.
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

Import Qz19cd.
Theorem registered_scan_transports_witness {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top (X:word 64->N->Prop) extra (post:word 64->(word 64->N->Prop)->(word 64->Prop)->list_zones->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall parts records zones old fresh,extra hp parts records zones ->catalog_directory s hp dir parts records zones ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
exists more rs zs,directory_growth hp parts records zones more rs zs /\catalog_directory t top dir more rs zs /\post top more rs zs) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns post.
Proof.
intros owns M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & Evidence) & IX) H Stop Al Span Cover DirCover IxCover G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg ((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] W;apply Read;unfold lookup_layout_cell;tauto. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
destruct(DirCover parts records zones old fresh Evidence Dir B T Group Sep)as(more & rs & zs & Step & Dt & Post).
assert(Protect:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more rs zs b k).
{ intros b k O;pose proof O as((q & m & Q & A & E) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q m Q).
apply(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ O ltac:(lia)Step). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg) Word). }
assert(HeatT:catalog_warm_rows t top more rs zs msg).
{ split;[exact(Protect _ _ (proj1 Heat))|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|intros b k S;apply Protect;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I b k S)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,more,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I b k S;apply Protect;exact(Sep r I b k S).
- rewrite G by(cbn;tauto);exact Name.
- intros b k S;apply Protect;exact(Safe b k S).
- exact(catalog_address_floor_after_growth hp dir _ _ _ _ _ _ floor Floor Bound Step).
- destruct Regions as(Bs & TxR & Ce & Bu & Ky);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- exact(conj(conj (Protect _ _ Packet) HeatT) Post).
Qed.
End Qz19ea.

Module Qz19eb.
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
Import Qz1664 Qz1663 Qz160c Qz1433 Qz847 Qz1439 Qz7d3 Qz1437 Qz1436 Qz3c6 Qz1a0 Qz9b Qzb Qz1d0 Qz1dd Qz848 Qz160e Qz1e3 Qza0 Qz1e Qzf Qzd Qz96 Qz12c.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem ensure_account_publish_storage_extent {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,stored_record_table caller ad tab1 l1(Build_record_table 0 32 32 4) /\heap_aligned caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail_addr s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem & KA1).
destruct(assigned_table_stage_tail_addr u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2 & KA2).
destruct(ensure_list_frame_publication_ready v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & HA & KA3 & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split.
{ apply(carry_empty_builder_table v caller ad tab1 l1 l1 0 [16;24;32] Mv Mc T1v);try lia;try solve[cbn;intuition lia];exact Keep3. }
split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qz19eb.

Module Qz19ec.
Import Base Classical.
Import words.
Import panSem.
Import Qz1662 Qz14fc Qz1bd Qz1c0 Qz5be Qz81b Qz819 Qz81e Qz1a0 Qz9b Qzb Qz81f Qz818 Qz1b6 Qz12c.
Open Scope N_scope.

Import Qz19e7 Qz1666 Qz14d4 Qz143d Qz14f5.
Lemma accounts_at_table_piece {F}(s:state 64 F)hp dir P vals ks ns ord half b n:
accounts_at s hp dir P vals ks ns ord half ->
table_segment dir ks ns ord(2*half)24 b n ->directory_table_piece s hp dir 20 24 P b n.
Proof.
intros[(Ly & Head & _ & Min & _ & _ & _ & End & Sep)|
(pos & next & Sep & ((Ly & Head) & _) & _ & _ & Min & _ & _ & _ & End & _)] Piece.
- exists ks,ns,ord,(n2w 0),(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half)) ltac:(auto)))(conj Sep Piece)).
- exists ks,ns,ord,pos,(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half)) ltac:(auto)))(conj Sep Piece)).
Qed.

Lemma account_table_apart_catalog_zone {F}(s:state 64 F)hp dir P vals ks ns ord half parts records zones b n ad k p len:
accounts_at s hp dir P vals ks ns ord half ->table_segment dir ks ns ord(2*half)24 b n ->
catalog_directory s hp dir parts records zones ->records ad ->zones ad k p len ->segment_apart b n p len.
Proof.
intros AT Seg (_ & _ & _ & _ & Index & Lists) Rec Zone.
destruct(catalog_coverage _ _ _ _ _ Lists ad k p len Rec Zone)as(q & span & Protected & Start & End).
pose proof(accounts_at_table_piece s hp dir P vals ks ns ord half b n AT Seg)as Piece.
pose proof(account_table_piece_apart s hp dir parts (framed_builder_value s parts (fun _ x=>records x)) P b n q span Index Piece Protected)as [Before|After];unfold segment_apart;lia.
Qed.
End Qz19ec.

Module Qz19ed.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import Qz1662 Qz1666 Qz19ec Qz19e7 Qz819 Qz81b Qz1bd Qz1607 Qz143d Qz14d4 Qz80b Qzd Qz1a0 Qzb Qz12c Qz1e Qz9b.
Open Scope N_scope.

Lemma accounts_with_both_regions {F}(s:state 64 F)hp tab P Q v w:
sourceBase<=w2n tab ->accounts_state s hp tab P v ->accounts_state s hp tab Q w ->
accounts_state s hp tab(fun b len=>P b len \/Q b len)v.
Proof.
intros Low A B;destruct(accounts_at_intro _ _ _ _ _ A)as(ks & ns & ord & half & AT).
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
assert(Sep:separated_segments (fun b len=>P b len \/Q b len)tab 24 ks ns ord(2*half)).
{ apply separated_from_parts;intros b n [Own|Own] c k Seg.
- exact(proj2(proj2(proj2(accounts_at_segments s hp tab P v ks ns ord half Low AT c k Seg)))b n Own).
- exact(account_table_piece_apart s hp tab Q w P c k b n B (accounts_at_table_piece s hp tab P v ks ns ord half c k AT Seg)Own). }
destruct AT as[(Ly & Hd & Em & Mn & Ak & An & Ao & End & _)|
(pos & next & _ & Ready & Nx & Twice & Mn & Ak & An & Ao & End & Rows)].
- left;exact(conj Ly(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- right;exists pos,next;exact(conj Sep(conj Ready(conj Nx(conj Twice(conj Mn(conj Ak(conj An(conj Ao(conj End Rows))))))))).
Qed.

Definition physical_account_query {F}(s:state 64 F)(hp tab key:word 64):=
exists (Q:word 64->N->Prop) vals,accounts_state s hp tab Q vals /\
(forall b len,Q b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall a,query_words key 20 a ->exists b len,Q b len /\contained_word b len a.

Lemma physical_account_query_frame {F}(s t:state 64 F)hp top tab key:
physical_account_query s hp tab key ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->physical_account_query t top tab key.
Proof.
intros(Q & vals & A & Fits & Cover) Grow Dom Byte Keep.
exists Q,vals;split;[exact(accounts_state_frame_extend s t hp top tab Q Q vals vals A Grow Dom Byte (fun b len O=>or_introl O)(fun v O=>O)Keep)|].
split;[intros b len O;specialize(Fits b len O);lia|exact Cover].
Qed.

Lemma catalog_physical_account_query {F}(s:state 64 F)hp tab parts records zones key:
catalog_directory s hp tab parts records zones ->
(forall a,query_words key 20 a ->exists b len,parts b len /\contained_word b len a) ->physical_account_query s hp tab key.
Proof.
intros(_ & _ & _ & Fits & Index & Lists) Cover.
exists parts,(framed_builder_value s parts(fun _ ad=>records ad));exact(conj Index(conj Fits Cover)).
Qed.

Theorem accounts_publish_physical_key {F}(s t:state 64 F) heap acc owns vals key ad ret:
accounts_state s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n acc ->
mapped s ->has_word s(strlit "t")acc ->has_word s(strlit "key")key ->has_word s(strlit "value")ad ->vals ad ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\accounts_state t stop acc owns vals /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros State Bounds (Q & vs & Other & QB & Qry) Fit Hp Al Limit Base M T K V Own Run.
destruct(accounts_publish s t heap acc (fun b len=>owns b len \/Q b len) vals key ad ret
(accounts_with_both_regions s heap acc owns Q vals vs Base State Other)
ltac:(intros b len [I|I];[apply Bounds|apply QB];exact I)
ltac:(intros a W;destruct(Qry a W)as(b & n & I & C);exists b,n;exact(conj(or_intror I)C))
Fit Hp Al Limit Base M T K V Own Run)as(top & H & A & Span & Both & Keep).
exists top;refine(conj H(conj A(conj Span(conj _ (fun b n a I=>Keep b n a(or_introl I)))))).
exact(accounts_state_frame_extend t t top top acc _ owns vals vals Both(N.le_refl _)eq_refl eq_refl (fun b n I=>or_introl(or_introl I))(fun v I=>I)(fun a _=>eq_refl)).
Qed.
End Qz19ed.

Module Qz19ee.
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

Import Qz1661.

Import Qz821 Qz837 Qz804 Qz81a.
Import Qz1662.

Import Base.
Import Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431 Qz7ce Qzc41 Qz1435 Qza14.
Import Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3 Qz978 Qz2cc Qz2c6 Qz163.
Import Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe Qz351 Qz34e.
Import Qz1663 Qz1662 Qz1661 Qz1660.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c Qz255 Qz256 ProtectedGlobal.
Import Qz76 Qz13f4 Qz1e2 Qz34d Qz170.
Import Qz7ff Qz824 Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19eb Qz1665.
Import Qz19ed.
Theorem storage_ensure_allocate_physical_key {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows', (exists r l,ptr=heap /\ rows' ptr r /\(forall p q,rows' p q ->rows p q \/(p=ptr /\q=r)) /\gas_cell t ptr 16=Word l /\
forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\acc_vals rows' ptr /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv(Acc & Base & AS) M K Q Fit Run.
pose proof Inv as(G & Reg);pose proof Reg as(Below & Data & Disj & Formed & Ro & Hp & Al & Limit).
pose proof(accounts_below s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1 & _ & O3).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & CallA & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl CallA)as(p & Ptr & Grow & Lim2 & -> & Mem & Gz) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold heap_ptr_at in Hp';rewrite Hp' in Ptr;injection Ptr as <-.
set(tab1:=heap_next heap(n2w 40)) in *.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ CallA M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite local_after_set by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ & _ & BeZ & _).
destruct(ensure_account_publish_storage_extent entry u heap tab1 _ Me He ltac:(unfold sourceBase in *;lia) Lim2 ltac:(apply aligned_align)(bind_same _ _ _) Grow Tail)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & Extent & HA & KA & At & Pub & FrU & Mc & AdC & Hc & Bd1 & Bd2 & Bd3 & Bd4 & Bd5 & Bd6 & Bd7 & (Bd8 & Bd9) & Before & Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries & Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Me) Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(xgroup_state_step X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1 & _ & Lfirst & _).
destruct T1 as((Dom0 & Cell0) & T88 & Empty1).
destruct(empty_storage_row caller l1 tab1 R no_segments ltac:(unfold sourceBase in *;lia) (proj2(proj2 Extent))
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks & ns & ord & half & St & Segs).
assert(Upper:forall c k,instance_segments(fresh_row tab1 ks ns ord half)c k ->w2n c+k<=w2n l1).
{ intros c k S;exact(proj2(proj2(row_segment_bounds caller l1 _ c k (proj1(proj2 St)) S))). }
assert(StHigh:reusable_storage_state caller stop (fresh_row tab1 ks ns ord half) R).
{ destruct St as(Width & Ready & Apart & Own);exact(conj Width(conj(raise_row_bound caller l1 stop _ Ready ltac:(lia))(conj Apart Own))). }
set(rn:=fresh_row tab1 ks ns ord half) in *.
assert(Cell:memory caller heap=Word(table_address rn)).
{ unfold gas_cell in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(xgroup_add_row X s0 caller heap stop rows R heap rn G1(N.le_refl _) ltac:(lia) ltac:(change(w2n heap+40<=w2n tab1);lia) ltac:(lia)
Cell DomH StHigh ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia) Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb)))) ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap /\q=rn)) in *.
pose proof(HA stop Hc)as AlC.
assert(RegC:storage_regions_inv caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold contained_word in Ca;lia. }
assert(InvC:xgroup_inv X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:accounts_state caller stop acc(prot_regions rows' R X)(acc_vals rows')).
{ apply(accounts_state_frame_extend s caller heap stop acc _ _ _ _ AS ltac:(lia) DomC BeC);[|intros v(r & H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec & r & [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold ensure_publish in Pub.
destruct(returning_sequence(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid & CallP & Back).
destruct(call_none _ _ _ _ CallP)as(b2 & ls2 & rt2 & v2 & z2 & EntryP & BodyP & ->).
pose proof EntryP as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mc),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in * end.
destruct(accounts_publish_physical_key en2 z2 stop acc(prot_regions rows' R X)(acc_vals rows')key heap v2 ASc(prot_bounds X s0 caller stop rows' R out InvC)
(physical_account_query_frame s caller heap stop acc key Q ltac:(lia) DomC BeC MemKeep) Fit Hc AlC Bd9 ltac:(lia) Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity) BodyP)as(stop2 & Ht2 & At2 & Bound2 & AS2 & Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2 & _ & Be2 & _).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as <-.
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(function_body guestFn_htab_set,en2)(proj1 Mc) setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:state_frame(set_locals(locals caller)z2)=state_frame z2)by reflexivity.
assert(FinalFrame:state_frame u=state_frame z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
exists stop2,rows';split.
{ exists rn,l1;split;[reflexivity|split;[right;split;reflexivity|split;[intros p q D;exact D|split]]].
- change(memory u (heap+n2w 16)%w=Word l1);rewrite(f_equal(fun st=>memory st (heap+n2w 16)%w)FinalFrame:memory u _=memory z2 _).
rewrite(Keep2 heap 24 _);[exact(proj1(proj2(proj1 Lfirst)))|right;right;exists heap,rn;split;[right;auto|right;auto]|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tab1);lia);lia.
- intros c k In;pose proof(Segs c k In);split;[change(w2n tab1<=w2n c)in H;lia|exact(Upper c k In)]. }
split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:state_frame u=state_frame z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(xinv_frame X s0 z2);[transitivity(state_frame u);[reflexivity|exact Fin]|].
split;[exact(xgroup_prot_frame X s0 caller z2 stop stop2 rows' R G2 ltac:(lia) Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:accounts_inv z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)stop2 acc rows' R X);
replace(state_frame T)with(state_frame z2)by(rewrite <-Fin;reflexivity) end.
exact AI.
Qed.
End Qz19ee.

Module Qz19ef.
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

Import Qz1661.

Import Qz821 Qz837 Qz804 Qz81a.
Import Qz1662.

Import Base.
Import Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431 Qz7ce Qzc41 Qz1435 Qza14.
Import Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3 Qz978 Qz2cc Qz2c6 Qz163.
Import Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe Qz351 Qz34e.
Import Qz1663 Qz1662 Qz1661 Qz1660.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c Qz255 Qz256 ProtectedGlobal.
Import Qz76 Qz13f4 Qz1e2 Qz34d Qz170.
Import Qz7ff Qz824 Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19eb Qz1665.
Import Qz19ee.
Import Qz19ed.
Theorem storage_ensure_account_physical_key {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc & Base & AS).
rewrite ensure_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
pose proof(accounts_outer s heap acc rows R X AS)as Outer.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by exact(xinv_frame X s0 s s1 heap rows R out F1 Inv).
assert(A1:accounts_inv s1 heap acc rows R X)by(change(accounts_inv(state_frame s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(K1:has_word s1(strlit "addr")key)by(unfold has_word,s1;rewrite local_after_set by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(return_value_eval _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(return_frame _ _ _ _ Gd)as Fu.
exists heap,rows;split;[intros;left;assumption|];split;[lia|split;[intros rec r H;exact H|split;[destruct Own as(r & H);exists r;exact(conj H(or_introl H))|split]]].
+ apply(xinv_frame X s0 s1);[exact Fu|exact I1].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap acc rows R X);
replace(state_frame T)with(state_frame s1)by(rewrite <-Fu;reflexivity) end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
assert(Q1:physical_account_query s1 heap acc key)by(change(physical_account_query(state_frame s1)heap acc key);rewrite F1;exact Q).
destruct(storage_ensure_allocate_physical_key X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q1 Fit Tail)as(heap' & rows' & (r & l & Eq & Row & Class & Field & Bounds) & Le & Incl & Own & I2 & A2).
exists heap',rows';split;[intros p q Member;destruct(Class p q Member)as[Old|(-> & ->)];[now left|right;exists l;auto]|];split;[exact Le|split;[exact Incl|split;[exists r;split;[exact Row|right;exists l;exact(conj Eq(conj Field Bounds))]|split]]].
+ apply(xinv_frame X s0 u);[reflexivity|exact I2].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap' acc rows' R X);
replace(state_frame T)with(state_frame u)by reflexivity end.
exact A2.
Qed.

Theorem storage_ensure_account_registry {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Group Accounts M Key Query Fit Run.
refine(storage_ensure_account_physical_key X s0 s t heap rows R out acc key ptr Group Accounts M Key _ Fit Run).
exists (prot_regions rows R X),(acc_vals rows);split;[exact(proj2(proj2 Accounts))|split].
- exact(prot_bounds X s0 s heap rows R out Group).
- intros a W;destruct(Query a W)as(b & n & I & C);exists b,n;exact(conj(or_intror(or_introl I))C).
Qed.
End Qz19ef.

Module Qz19f0.
Import Base Classical.
Import words.
Import panSem.
Import Qz14d4 Qz14eb Qz1445 Qz1446 Qz819 Qz12c Qz19e3 Qz19e8 Qza12 Qz1661 Qz1665 Qz160e Qze32.
Open Scope N_scope.

Theorem private_storage_after_ensure {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr:
xgroup_inv X origin s hp rows R out ->catalog_directory s hp tab parts records zones ->
catalog_directory u h tab more rs zs ->directory_growth hp parts records zones more rs zs ->
private_catalog_creation u ptr records zones rs zs ->
(forall p r,nextrows p r ->rows p r \/exists l,p=ptr /\ptr=hp /\gas_cell u ptr 16=Word l /\
forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
private_storage_apart rows R records zones ->private_storage_apart nextrows R rs zs.
Proof.
intros Group Cat Dir (_ & GrowRecords & GrowZones) (Created & NewZones) Registry Apart c k Source.
destruct Cat as(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit]).
assert(Carry:w2n c+k<=w2n hp ->(R c k \/exists p r,rows p r /\instance_segments r c k) ->
(forall ad,rs ad ->segment_apart ad 40 c k) /\forall b len,catalog_regions rs zs b len ->segment_apart b len c k).
{ intros End Member;destruct(Apart c k Member)as(OldRec & OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p & r & Member & Seg)].
- apply Carry;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|auto].
- destruct(Registry p r Member)as[Was|(l & -> & -> & Field & Ext)].
+ apply Carry;[|right;exists p,r;auto].
destruct(proj1(proj1(proj1 Group))p r Was)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(row_segment_bounds s hp r c k Ready Seg))).
+ destruct(Ext c k Seg)as(Low & High);split.
* intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b & n & O & Start & End);specialize(Bounds b n O);left;lia.
* intros b len Known;destruct(NewZones b len Known)as[(p & j & Old & Z)|(l' & Seen & Start)].
-- specialize(Limit p j b len Old Z);left;lia.
-- rewrite Field in Seen;injection Seen as <-;right;lia.
Qed.

Theorem private_storage_after_update {F}(s:state 64 F)hp tab parts records zones rows rows' R R':
catalog_directory s hp tab parts records zones ->private_storage_apart rows R records zones ->
(forall c k,R' c k -> R c k \/w2n hp<=w2n c) ->
(forall p r,rows' p r ->forall c k,instance_segments r c k ->
(exists old,rows p old /\instance_segments old c k) \/w2n hp<=w2n c) ->
private_storage_apart rows' R' records zones.
Proof.
intros(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit]) Apart Regions Registry c k Source.
assert(New:w2n hp<=w2n c ->(forall ad,records ad ->segment_apart ad 40 c k) /\
forall b len,catalog_regions records zones b len ->segment_apart b len c k).
{ intros Start;split.
- intros ad Old;destruct(Recs ad Old)as(b & n & O & B & E);specialize(Bounds b n O);left;lia.
- intros b len(p & j & Member & Z);specialize(Limit p j b len Member Z);left;lia. }
destruct Source as[L|(p & r & Member & Seg)].
- destruct(Regions c k L)as[Old|Above];[apply Apart;auto|exact(New Above)].
- destruct(Registry p r Member c k Seg)as[(old & O & Sg)|Above];[apply Apart;right;exists p,old;auto|exact(New Above)].
Qed.
End Qz19f0.

Module Qz19f1.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qza12 Qz12c Qz19e4 Qz19e3.
Import Qz19ef Qz19f0 Qz19e8.
Theorem storage_add_registered_directory_prefix {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial add_body s ->
xgroup_inv X s0 s hp rows R out ->accounts_inv s hp acc rows R X ->catalog_directory s hp acc segments records zones ->
has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->
(forall a,query_words key 20 a ->exists b n,segments b n /\contained_word b n a) ->
private_storage_apart rows R records zones ->evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
exists u last ptr top nextrows more rs zs r,
reached add_body s after_ensure u /\evaluate(after_ensure,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
has_word u(strlit "ad")ptr /\nextrows ptr r /\rs ptr /\ (rows ptr r \/exists l,ptr=hp /\gas_cell u ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\private_catalog_creation u ptr records zones rs zs /\private_storage_apart nextrows R rs zs /\
xgroup_inv X s0 u top nextrows R out /\ accounts_inv u top acc nextrows R X /\
directory_growth hp segments records zones more rs zs /\catalog_directory u top acc more rs zs /\
builder_segments_agree s u segments /\
w2n hp<=w2n top /\(forall k,k<>strlit "ad" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Base Root Inv AI Cat K Fit QX QC Apart Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(reached_root add_body s)as At;rewrite write_body_shape in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & Args & Look & Visit & Call1 & Post & Tail & Exit & Cl).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[ProofBatch0071.Qz160c.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct val as[[ptr]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ien:xgroup_inv X s0 en hp rows R out)by exact(xinv_frame X s0 s en hp rows R out eq_refl Inv).
assert(Aen:accounts_inv en hp acc rows R X)by(change(accounts_inv(state_frame en)hp acc rows R X);exact AI).
assert(Cen:catalog_directory en hp acc segments records zones)by exact(catalog_directory_same_frame s en hp acc segments records zones eq_refl Cat).
destruct(storage_ensure_account_registry X s0 en mid hp rows R out acc key ptr Ien Aen Ms eq_refl QX Fit Call1)as(top & nextrows & Class & Le & Inc & (r & Fresh & Origin) & Ig & Ag).
pose proof(proj2 Inv)as(_ & _ & _ & _ & _ & H & Al & Limit).
change(reached add_body s (function_body guestFn_bal_ensure_account) en)in Visit.
destruct(catalog_directory_ensure_private initial en mid hp acc segments records zones key ptr M Base(reached_trans _ _ _ _ _ _ Root Visit) Cen Al Limit eq_refl QC Fit Call1)
as(stop & more & rs & zs & AS & Span & Rec & Ext & Agree & Growth & Private & Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_ & _ & _ & _ & _ & Ph & _);unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in * end;exists u,last,ptr,stop,nextrows,more,rs,zs,r.
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply local_at_set|split;[exact Fresh|split;[exact Rec|split;[exact Origin|split;[exact Private|split;[exact(private_storage_after_ensure X s0 s mid hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart)|]]]]]]]]].
split;[exact(xinv_frame X s0 mid u stop nextrows R out eq_refl Ig)|split;[change(accounts_inv(state_frame u)stop acc nextrows R X);exact Ag|split;[exact Growth|split;[exact(catalog_directory_same_frame mid u stop acc more rs zs eq_refl Final)|split;[exact Agree|split;[exact Le|intros name Other;unfold u;rewrite local_after_set by exact Other;reflexivity]]]]]].
Qed.
End Qz19f1.

Module Qz19f2.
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

Import Qz1661.

Import Qz821 Qz837 Qz804 Qz81a.
Import Qz1662.

Import Base.
Import Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431 Qz7ce Qzc41 Qz1435 Qza14.
Import Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3 Qz978 Qz2cc Qz2c6 Qz163.
Import Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe Qz351 Qz34e.
Import Qz1663 Qz1662 Qz1661 Qz1660.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c Qz255 Qz256 ProtectedGlobal.
Import Qz76 Qz13f4 Qz1e2 Qz34d Qz170.
Import Qz7ff Qz824 Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19eb Qz1665.
Import Qz165f Qz817.
Theorem storage_insert_region_origin {F} X(s0 s t:state 64 F) heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->
resident_table_query(table_address r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qza12.table_stride r0)key 32 ->
mapped s ->has_word s(strlit "t")(table_address r0) ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,(forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\table_address r1=table_address r0 /\xgroup_inv X s0 t stop(replace_row rows rec0 r1)R out.
Proof.
intros a0(G & Reg) H0 Rel M T K V Rv Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Rel,Owned.
destruct(valued_set_resident_key s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' & Out).
pose proof(reusable_set_segment s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->contained_word b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1 & B2 & B3).
exact(Frame b len x B1 B2 B3(proj1(apart_as_segments R r0)Apart b len Rb)Cx). }
destruct(setter_keeps_frontier(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & H & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h & P & Ah).
rewrite H in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Reg':storage_regions_inv t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia) Keep).
destruct Rows' as[Same|(nodes & order & stop' & H' & _ & Grown)].
- exists stop,r0;split;[intros;left;assumption|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(raise_row_bound t heap stop r0 Same Grows)|split;[exact Apart|rewrite <-B32;exact Out]]].
- unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
set(r1:=Qze35.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,Qze35.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order table_address]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,r1,Qze35.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.
End Qz19f2.

Module Qz19f3.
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
Import Qz160e Qz7f5 Qz382 Qz432 Qze35 Qzf26.



Import Qz1610.
Import Qz1661 Qz165f Qz817 Qz19db Qzf12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19f2.
Theorem storage_miss_region_origin {F} X(s0 s u:state 64 F) rows rec0 r heap R out key:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qza12.table_stride r)key 32 ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,(forall c k,R1 c k ->R c k \/w2n heap<=w2n c) /\(forall c k,instance_segments r1 c k ->instance_segments r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(storage_new_list_above X s0 en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(storage_insert_region_origin X s0 en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Regions & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split;[intros b k [Old|[[-> _]|[-> _]]];auto;right;lia|split;[intros c k Seg;destruct(Regions c k Seg);[left;assumption|right;lia]|]]. split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.
End Qz19f3.

Module Qz19f4.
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

Import Qz1661.

Import Qz821 Qz837 Qz804 Qz81a.
Import Qz1662.

Import Base.
Import Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431 Qz7ce Qzc41 Qz1435 Qza14.
Import Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3 Qz978 Qz2cc Qz2c6 Qz163.
Import Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe Qz351 Qz34e.
Import Qz1663 Qz1662 Qz1661 Qz1660.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c Qz255 Qz256 ProtectedGlobal.
Import Qz76 Qz13f4 Qz1e2 Qz34d Qz170.
Import Qz7ff Qz824 Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19eb Qz1665.
Import Qz1669 Qz4c7.
Theorem storage_upsert_region_origin {F} X(s0 s u:state 64 F) rows heap R out l idx nv ret:
xgroup_inv X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(write_upsert,s)=(Some(panSem.Return ret),u) ->
exists stop R',(forall b k,R' b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\xgroup_inv X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z2 & u6 & Args & Look & Body & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact M.
assert(Ie:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(xgroup_inv_upsert X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop & base & slots & ptr & -> & Grow & Inv2 & Rb & Start & End & Slots & Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in *.
assert(I6:xgroup_inv X s0 s6 stop rows(upsert_regions R heap base slots)out)by(apply(xinv_frame X s0 z2);[reflexivity|exact Inv2]).
assert(He:has_word s6(strlit "e")ptr)by(unfold has_word,s6;apply local_at_set).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite local_after_set by discriminate;exact V).
clearbody s6.
destruct(returning_sequence(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))) _ _ _ eq_refl Tail)as(u7 & Store & Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(increment_eval s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_ & Below6 & _).
destruct(Below6 base(slots*40)Rb)as(_ & _ & B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(bounded_store_effect _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite frame_slot_offset by lia;lia) Width Store)as(GlobS & Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite frame_slot_offset by lia;reflexivity).
pose proof(xgroup_inv_interval_write X s0 s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia) ltac:(lia) ltac:(lia) Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(upsert_regions R heap base slots);split;[intros b k [P|[-> [_ Above]]];auto|]. split;[exact Grow|split;[exact Incl|]].
apply(xinv_frame X s0 u7);[reflexivity|exact I7].
Qed.
End Qz19f4.

Module Qz19f5.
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
Import Qz160e Qz7f5 Qz382 Qz432 Qze35 Qzf26.



Import Qz1610.
Import Qz1661 Qz165f Qz817 Qz19db Qzf12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19f3 Qz19f4 Qz1669.
Theorem storage_lookup_region_origin {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qza12.table_stride r)key 32 ->
evaluate(write_lookup,s)=(Some(panSem.Return ret),z) ->
exists stop R' r',(forall c k,R' c k ->R c k \/w2n heap<=w2n c) /\(forall c k,instance_segments r' c k ->instance_segments r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\table_address r'=tab /\xgroup_inv X s0 z stop(replace_row rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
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
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:state_frame s2=state_frame s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite local_after_set by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite local_after_set by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(returning_sequence write_choice write_upsert _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.Qz160c.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
- (* missing row *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:has_word s2(strlit "t")tab)by(unfold has_word;rewrite Os2 by discriminate;exact T).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word;rewrite Os2 by discriminate;exact K).
destruct(storage_miss_region_origin X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)
as(stop1 & R1 & r1 & ListOrigin & RowOrigin & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(storage_upsert_region_origin X s0 u3 u2(replace_row rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop & R' & FinalOrigin & Grow & Incl & I4).
exists stop,R',r1;split;[intros c k S;destruct(FinalOrigin c k S)as[P|P];[exact(ListOrigin c k P)|right;lia]|split;[exact RowOrigin|]]. split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact I4].
- (* existing row: l := m.1 *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap rows R out)by(apply(xinv_frame X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply local_at_set).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
clearbody s3.
destruct(storage_upsert_region_origin X s0 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop & R' & FinalOrigin & Grow & Incl & I4).
exists stop,R',r;split;[exact FinalOrigin|split;[intros;auto|]]. split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact(xreplace_row_self_inv X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End Qz19f5.

Module Qz19f6.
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

Import Qz1661.

Import Qz821 Qz837 Qz804 Qz81a.
Import Qz1662.

Import Base.
Import Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431 Qz7ce Qzc41 Qz1435 Qza14.
Import Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3 Qz978 Qz2cc Qz2c6 Qz163.
Import Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe Qz351 Qz34e.
Import Qz1663 Qz1662 Qz1661 Qz1660.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c Qz255 Qz256 ProtectedGlobal.
Import Qz76 Qz13f4 Qz1e2 Qz34d Qz170.
Import Qz7ff Qz824 Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19eb Qz1665.
Import Qz1666 Qz166a Qz19f5 Qz1669.
Theorem storage_lookup_accounts_origin {F} X(s0 s3 last:state 64 F)heap1 rows1 R out acc w r slot idx nv ret:
xgroup_inv X s0 s3 heap1 rows1 R out ->accounts_inv s3 heap1 acc rows1 R X ->rows1 w r ->mapped s3 ->
has_word s3(strlit "t")(table_address r) ->has_word s3(strlit "slot")slot ->has_word s3(strlit "idx")idx ->
FLOOKUP(locals s3)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
evaluate(write_lookup,s3)=(Some(panSem.Return ret),last) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n heap1<=w2n c) /\
(forall c k,instance_segments r' c k ->instance_segments r c k \/w2n heap1<=w2n c) /\
w2n heap1<=w2n top /\(forall b len,R b len ->R' b len) /\table_address r'=table_address r /\
xgroup_inv X s0 last top(replace_row rows1 w r') R' out /\ accounts_inv last top acc(replace_row rows1 w r') R' X.
Proof.
intros I3 A3 Hr M3 T3 K3 Id3 V3 Shp QS Rest.
destruct A3 as(Acc3 & Base3 & AS3);destruct(accounts_at_intro _ _ _ _ _ AS3)as(ks & ns & ord & half & AT).
set(Y:=table_segment acc ks ns ord(2*half)24).
assert(W:widen_ok heap1 rows1 R Y).
{ intros c k Seg;destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(x_widen X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(x_resident_any _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(storage_lookup_region_origin _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)
as(stop & R' & r' & Lists & Segs & Le & InclR & Addr & I4).
pose proof I3 as((_ & _ & Fz3) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
pose proof(x_narrow X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4 & _ & Be4 & _).
set(rows2:=replace_row rows1 w r') in *.
assert(AT4:accounts_at last stop acc(prot_regions rows2 R' X)(acc_vals rows2)ks ns ord half).
{ apply(accounts_at_frame s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply separated_from_parts;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_ & _ & _ & ApR & ApRows).
destruct O as[Rb|[Xb|(rec & q & H & [S'|(-> & ->)])]].
+ exact(ApR b0 n0 Rb).
+ destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_ & _ & _ & Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+ exact(proj1(ApRows rec q H)b0 n0 S').
+ exact(proj2(ApRows rec q H)).
- intros v(q & Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries & Good).
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(write_lookup,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,R',r';split;[exact Lists|split;[exact Segs|split;[exact Le|split;[exact InclR|split;[exact Addr|split;[exact I5|]]]]]].
split;[rewrite GA;exact Acc3|split;[exact Base3|exact(accounts_at_elim _ _ _ _ _ _ _ _ _ AT4)]].
Qed.
End Qz19f6.

Module Qz19f7.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz166a Qz99 Qz1669 Qz1666 Qz160e Qza12.
Import Qz19de.
Import Qz19f5.
Import Qz19f6.
Theorem storage_add_suffix_accounts {F} X(s0 s t:state 64 F)hp rows R out acc ad r slot idx nv ret:
mapped s ->accounts_inv s hp acc rows R X ->xgroup_inv X s0 s hp rows R out ->rows ad r ->has_word s(strlit "ad")ad ->
has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n hp<=w2n c) /\
(forall c k,instance_segments r' c k ->instance_segments r c k \/w2n hp<=w2n c) /\
w2n hp<=w2n top /\(forall b len,R b len ->R' b len) /\table_address r'=table_address r /\
xgroup_inv X s0 t top(replace_row rows ad r') R' out /\accounts_inv t top acc(replace_row rows ad r') R' X.
Proof.
intros M AI Inv Hr Ad Slot Index Value Shape Query Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv & last & Read & Rest & ->).
pose proof Inv as(((Rows & _) & _ & Frozen) & _);destruct(Rows ad r Hr)as(Field & InDom & _).
cbn[ProofBatch0071.Qz160c.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as <-.
set(u:=set_var(strlit "t")(Val(Word(table_address r)))s)in *.
assert(Iu:xgroup_inv X s0 u hp rows R out)by exact(xinv_frame X s0 s u hp rows R out eq_refl Inv).
assert(T:has_word u(strlit "t")(table_address r))by(unfold u,has_word;apply local_at_set).
assert(K:has_word u(strlit "slot")slot)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Slot).
assert(I:has_word u(strlit "idx")idx)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite local_after_set by discriminate;exact Value).
assert(Au:accounts_inv u hp acc rows R X)by(change(accounts_inv(state_frame u)hp acc rows R X);exact AI).
destruct(storage_lookup_accounts_origin X s0 u last hp rows R out acc ad r slot idx nv ret Iu Au Hr M T K I V Shape Query Rest)
as(top & R' & r' & Lists & Segs & Grow & Incl & Addr & Post & Acc).
exists top,R',r';split;[exact Lists|split;[exact Segs|split;[exact Grow|split;[exact Incl|split;[exact Addr|]]]]].
split;[apply(xinv_frame X s0 last);[reflexivity|exact Post]|change(accounts_inv(state_frame last)top acc(replace_row rows ad r')R' X);exact Acc].
Qed.
End Qz19f7.

Module Qz19f8.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19d5 Qz19d6 Qz19d9 Qz14fe Qz1446 Qz14fd Qz143c Qz3c6 Qz1666 Qza12 Qz257.
Import Qz19da Qz19df.
Import Qz19e5 Qz19e8.
Import Qz19f1 Qz19f7 Qz19f0 Qz160e.
Theorem storage_add_returns_private_group {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial add_body s ->
xgroup_inv X s0 s hp rows R out ->accounts_inv s hp acc rows R X ->catalog_directory s hp acc parts records zones ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
w2n key+20<=dimword 64 ->(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->
(forall a,query_words key 20 a ->exists b n,parts b n /\contained_word b n a) ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
private_storage_apart rows R records zones ->
evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
exists top more rs zs nextregions nextrows,w2n hp<=w2n top /\directory_growth hp parts records zones more rs zs /\catalog_directory t top acc more rs zs /\private_storage_apart nextrows nextregions rs zs /\xgroup_inv X s0 t top nextrows nextregions out /\accounts_inv t top acc nextrows nextregions X.
Proof.
intros M Base Root Inv AI Cat Ad Sl Id V Shape Fit Addr Qc Qs Sites Run.
destruct(storage_add_registered_directory_prefix X initial s0 s t hp rows R out acc key ret parts records zones M Base Root Inv AI Cat Ad Fit Addr Qc Sites Run)
as(u & last & ptr & h & nextrows & more & rs & zs & r & Site & Tail & Exit & Ptr & Row & Member & Origin & Created & Private & Iu & Au & Growth & Dir & Agree & PrefixGrow & Loc).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Mu.
pose proof(ensured_storage_separation X s0 s u hp h rows nextrows R out acc parts records zones more rs zs ptr r Inv Cat Au Row Dir Origin Growth Created Sites)as Disjoint.
assert(K:has_word u(strlit "slot")slot)by(unfold has_word;rewrite Loc by discriminate;exact Sl).
assert(I:has_word u(strlit "idx")idx)by(unfold has_word;rewrite Loc by discriminate;exact Id).
assert(Val:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(rewrite Loc by discriminate;exact V).
destruct(storage_add_suffix_accounts X s0 u last h nextrows R out acc ptr r slot idx nv ret Mu Au Iu Row Ptr K I Val Shape Qs Tail)
as(top & R' & r' & ListOrigin & RowOrigin & Grow & Inc & Same & Final & Accounts).
pose proof(proj2 Final)as(_ & _ & _ & _ & _ & Post & _).
pose proof(proj2 Iu)as(_ & _ & _ & _ & _ & H & Al & Limit).
assert(Keep:forall b len,directory_read_piece u h acc more rs zs b len ->
forall a,contained_word b len a ->memory last a=memory u a).
{ intros b len Piece a Cell;destruct(directory_piece_bounds u h acc more rs zs Dir b len Piece)as(Low & Width & Bound).
destruct(Disjoint b len Piece)as(Diff & Lists).
refine(storage_add_suffix_physical_word X s0 u last h nextrows R out ptr r slot idx nv ret b len a Mu Iu Row Ptr K I Val Shape Qs Low Width Bound Cell Diff _ Tail).
intros c k Only;pose proof(Lists c k Only);unfold contained_word,segment_apart in *;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Be & _).
assert(Name:FLOOKUP(globals last)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts")).
{ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(after_ensure,u)(proj1 Mu) eq_refl _ _ Tail). }
assert(Done:catalog_directory last top acc more rs zs).
{ apply(catalog_directory_piece_frame u last h top acc more more rs zs Dir Mu D Be Post Grow(or_introl eq_refl)Name).
intros b n P a W;exact(Keep b n P a W). }
set(postrows:=replace_row nextrows ptr r').
assert(Separated:private_storage_apart postrows R' rs zs).
{ refine(private_storage_after_update u h acc more rs zs nextrows postrows R R' Dir Private ListOrigin _).
intros p q [(Ne & Old)|(-> & ->)] c k Seg.
- left;exists q;auto.
- destruct(RowOrigin c k Seg)as[Was|Above];[left;exists r;auto|right;assumption]. }
exists top,more,rs,zs,R',postrows;split;[lia|split;[exact Growth|split;[exact(catalog_directory_same_frame last t top acc more rs zs Exit Done)|split;[exact Separated|split]]]].
- apply(xinv_frame X s0 last);[exact Exit|exact Final].
- change(accounts_inv(state_frame t)top acc postrows R' X);rewrite Exit;exact Accounts.
Qed.
End Qz19f8.

Module Qz19f9.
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
Definition storage_scan_ownership {F} X (s:state 64 F) dir out hp (parts:word 64->N->Prop) records zones :=
exists origin registry regions,xgroup_inv X origin s hp registry regions out /\ accounts_inv s hp dir registry regions X /\private_storage_apart registry regions records zones.
End Qz19f9.

Module Qz19fa.
Import Base Classical.
Import words.
Import panSem.
Import Qz143d Qz834 Qz82c Qz81f Qz1bd Qz1c0 Qz1b6 Qz12c Qze32.
Open Scope N_scope.

Lemma directory_allocated_records {F}(s:state 64 F)hp dir parts(records:word 64->Prop):
builder_index s hp dir 20 24 parts(fun _ p=>records p) ->
owned_terminal_table s dir(n2w 20*n2w 8)%w records.
Proof.
intros[(ks & ns & ord & half & Layout & Head & _) |(_ & Vals)].
- destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
exists ns,(n2w 1);split;[exact Nodes|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v Small;change(0<w2n i<1)in Small;lia.
- destruct Vals as(ns & nx & Nodes & Next & Values);exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v I Tag Value;exact(Values i v I Tag Value s(fun _ _ _ _ _=>eq_refl)).
Qed.

Theorem directory_index_common_records {F}(s:state 64 F)hp dir parts other (records extra:word 64->Prop):
builder_index s hp dir 20 24 parts(fun _ p=>records p) -> builder_index s hp dir 20 24 other(fun _ p=>extra p) ->
builder_index s hp dir 20 24 parts(fun _ p=>records p /\extra p).
Proof.
intros[Empty|(Live & ns & nx & Ns & Nx & Vals)] More;[now left|right;split;[exact Live|]].
destruct(directory_allocated_records s hp dir other extra More)as(nodes & next & D & E & Added).
destruct D as(_ & D),E as(_ & E);rewrite(proj2 Ns)in D;injection D as <-;rewrite(proj2 Nx)in E;injection E as <-.
exists ns,nx;split;[exact Ns|split;[exact Nx|]].
intros i v I Tag Value u Kept;exact(conj(Vals i v I Tag Value u Kept)(Added i v I Tag Value)).
Qed.
End Qz19fa.

Module Qz19fb.
Import Base Classical.
Import words.
Import panSem.
Import Qz1445 Qz1446 Qz10c4 Qz12c Qz9b Qz14d4 Qz819 Qz19fa.
Open Scope N_scope.

Definition common_list_zones (az bz:list_zones):list_zones:=
fun ad kind b len=>covers_list_region(az ad kind)b len /\covers_list_region(bz ad kind)b len.
Lemma common_resident_list {F}(s:state 64 F) az bz ad kind:
let off:=account_list_offset kind in let width:=account_list_width kind in
resident_account_list s(az ad kind)ad off width ->resident_account_list s(bz ad kind)ad off width ->
resident_account_list s(common_list_zones az bz ad kind)ad off width.
Proof.
intros off width (l & buf & n & cap & Slot & Vec & Used & Pos & Width & Lo & More & End & Header & Data)
(l' & buf' & n' & cap' & Slot' & Vec' & Used' & Pos' & _ & _ & _ & End' & Header' & Data').
rewrite Slot in Slot';injection Slot' as <-.
pose proof Vec as(V0 & V8 & V16);destruct Vec' as(V0' & _ & V16').
rewrite V0 in V0';injection V0' as <-;rewrite V16 in V16';injection V16' as E.
assert(C:cap<dimword 64 /\cap'<dimword 64)by(pose proof(w2n_lt heap_limit);nia).
rewrite !N.mod_small in E by lia;subst cap'.
exists l,buf,n,cap;split;[exact Slot|split;[exact Vec|split;[exact Used|split;[exact Pos|split;[exact Width|split;[exact Lo|split;[exact More|split;[exact End|split]]]]]]]].
- exists l,24;split;[exact(conj Header Header')|lia].
- exists buf,(cap*width);split;[exact(conj Data Data')|lia].
Qed.

Theorem common_account_list_catalog {F}(s:state 64 F)hp parts other records extra az bz:
account_list_catalog s hp parts records az ->account_list_catalog s hp other extra bz ->
account_list_catalog s hp parts (fun p=>records p /\extra p)(common_list_zones az bz).
Proof.
intros [L R C A P B] [L' R' C' A' P' B'];constructor.
- intros ad [Known Other] k;apply(common_resident_list s az bz ad k (L ad Known k)(L' ad Other k)).
- intros ad [Known _];exact(R ad Known).
- intros ad k b len [Known _] [(v & n & Z & Low & High) _].
destruct(C ad k v n Known Z)as(x & size & Own & Start & End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len [Known _] [Other _] [(v & n & Z & Low & High) _].
destruct(A ad peer k v n Known Other Z);unfold segment_apart;lia.
- intros ad peer k j [Known _] [Other _] Ne b len q size [(v & n & Z & Low & High) _] [(w & m & Q & Start & End) _].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold segment_apart;lia.
- intros ad k b len [Known _] [(v & n & Z & Low & High) _];specialize(B ad k v n Known Z);lia.
Qed.
Theorem common_catalog_directory {F}(s:state 64 F)hp dir parts other records extra az bz:
catalog_directory s hp dir parts records az ->catalog_directory s hp dir other extra bz ->
catalog_directory s hp dir parts(fun p=>records p /\extra p)(common_list_zones az bz).
Proof.
intros(H & Name & Low & Bounds & Index & Lists)(_ & _ & _ & _ & Index' & Lists').
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- exact(directory_index_common_records s hp dir parts other records extra Index Index').
- exact(common_account_list_catalog s hp parts other records extra az bz Lists Lists').
Qed.
End Qz19fb.

Module Qz19fc.
Import Base Classical.
Import words.
Import panSem.
Import Qz19fb Qz1773 Qz19cd Qz19f9 Qz14d4 Qzd81 Qz1505 Qz14ff Qz1509 Qz1446 Qz1770 Qz1564 Qz1507 Qz19e8 Qz819 Qz176d Qz1a0 Qz12c Qz9b.
Open Scope N_scope.

Theorem register_independent_storage_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X out hp privateParts privateRecords privateZones:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
catalog_directory s hp dir privateParts privateRecords privateZones ->
storage_scan_ownership X s dir out hp privateParts privateRecords privateZones ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir out).
Proof.
intros(T & h & parts & records & zones & old & fresh & index & H & Dir & B & Tx & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)
Private (origin & registry & R & Before & Accounts & Own).
pose proof(proj1 Private)as P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
set(rs:=fun p=>records p /\privateRecords p);set(zs:=common_list_zones zones privateZones).
assert(Protect:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region parts rs zs b k).
{ intros b k (C & A & Z);split;[exact C|split].
- intros p [O _];exact(A p O).
- intros p j q len [O _] [(v & size & Known & Lower & Upper) _];destruct(Z p j v size O Known);unfold segment_apart;lia. }
assert(JoinDir:catalog_directory s h dir parts rs zs)by exact(common_catalog_directory s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:catalog_address_floor dir rs zs floor).
{ destruct Floor as(Low & FloorRecord & Min);split;[exact Low|split;[intros p [O _];exact(FloorRecord p O)|]].
intros p j b k [O _] [(q & len & Known & L & U) _];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:catalog_warm_rows s h parts rs zs msg).
{ destruct Heat as(C & warm & W & Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Live & Tab);split;[exact Live|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:private_storage_apart registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR & PZ);split;[intros p [_ O];exact(PR p O)|].
intros b len(p & j & [_ O] & _ & q & size & Z & Low & High).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold segment_apart;lia. }
split;[exact T|exists h,parts,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|exists origin,registry,R;auto].
Qed.
End Qz19fc.

Module Qz19fd.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz154b Qz2ef Qz80b Qz1d5 Qz2c0 Qzc41.
Import Qz14f9 Qz1539 Qz1538 Qz513 Qz136 Qz822 Qzc7 Qz1e3 Qz336 Qza8 Qz3b0.
Import Qz14db Qz14e5 Qz13f0.
Lemma account_remove_tail_word {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->records ad ->
eval s(RField 1(loc "m"))=Some(ValWord ad) ->has_word s(strlit "which")(n2w(account_list_offset k)) ->
has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(removal_tail false,s)=(Some(panSem.Return rv),t) ->forall a,(forall p len,zones ad k p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir A Read Off Width Id Run a0 Away.
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (removal_call false) eq_refl) Run)as(u & Step & End).
destruct(returning_local_call s u None (strlit "bal_list_remove_idx")(removal_args false) Step)as(b & ls & sh & v & fin & (vs & Args & Look & Tick) & Call & Frame & Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(account_list_width k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as <-.
destruct(scalar_load_word _ _ _ E)as(l & ->).
destruct(loaded_value_address s _ l E)as(a & Addr & _ & Cell);destruct(addition_inputs s _ _ _ Addr)as(p & delta & P & D & Eq).
rewrite Read in P;injection P as <-;change(eval s(loc "which")=Some(ValWord(n2w(account_list_offset k))))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
assert(Decl:FLOOKUP guest_table(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(resident_slot_at_update s (zones ad k) ad (account_list_offset k)(account_list_width k) l hp
(catalog_lists _ _ _ _ _ Lists ad A k) Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Lists ad k p len A Z))
as(d & n & cap & Order & Before & Old & (p & len & P & PL & PH) & (q & size & Q & QL & QH) & (Words & Used & Cap & WidthPos & Span & Rest)).
destruct Words as(Data & Count & Capacity).
assert(Small:account_list_width k+32<dimword 64 /\ w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;destruct k;cbn [account_list_width] in *;nia).
assert(Diff:a0<>(l+n2w 8)%w).
{ intros Eq;subst a0;specialize(Away p len P);unfold segment_apart in Away;rewrite(frame_slot_offset l 8)in Away by(pose proof(w2n_lt d);lia);lia. }
assert(Outside:w2n a0+8<=w2n d \/ w2n d+n*account_list_width k<=w2n a0).
{ specialize(Away q size Q);unfold segment_apart in Away;nia. }
pose proof(builder_remove_list_frame entry fin l d n (account_list_width k) v (proj1 M) eq_refl eq_refl Data Count WidthPos (proj1 Small)(proj2 Small) Call a0 Diff Outside)as Keep.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn [evaluate_body eval]in End;injection End as _ <-.
change(memory(state_frame u)a0=memory s a0);rewrite Frame;exact Keep.
Qed.
End Qz19fd.

Module Qz19fe.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a.
Import Qz154b Qz2ef Qz80b Qz1d5 Qz2c0 Qzc41.
Import Qz14f9 Qz1539 Qz1538 Qz513 Qz136 Qz822 Qzc7 Qz1e3 Qz336 Qz3b0.
Import Qz154c Qz82b Qz827 Qz829 Qza0 Qz14ce.
Import Qz19fd.
Theorem account_remove_change_word {F}(s t:state 64 F)hp tab segments records zones k key idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->has_word s(strlit "addr")key ->
has_word s(strlit "which")(n2w(account_list_offset k)) ->has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->forall a,(forall ad p len,records ad ->zones ad k p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir Key Off Width Id Run a0 Away;pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (removal_lookup false)s) Run)
as(vs & b & ls & rt & val & z & last & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [removal_table removal_key extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[->|(st & v & Site & LoadedValue & ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [removal_choice evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(removal_guard false))in Tail;cbn [removal_guard removal_row removal_return evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry) with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(removal_tail false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-.
change(memory(state_frame t)a0=memory(state_frame s)a0);rewrite Exit;change(memory(state_frame z)a0=memory(state_frame s)a0);now rewrite Fr.
- destruct(scalar_load_word _ _ _ LoadedValue)as(ad & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [removal_choice evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(removal_guard false))in Tail;cbn [removal_guard removal_row removal_return evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry) with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(removal_tail false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(removal_tail false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(builder_index_values s hp tab 20 24 segments(fun _ p=>records p) Index)as(Layout & Values).
pose proof(outer_hit_owned get z tab key ad records (proj1 M) eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(memory(state_frame t)a0=memory s a0);rewrite Exit.
transitivity(memory entry a0);[|change(memory(state_frame z)a0=memory(state_frame s)a0);now rewrite Fr].
refine(account_remove_tail_word entry last hp tab segments records zones k ad idx rv (path_mapped _ _ _ _ M At)
(catalog_directory_same_frame s entry hp tab segments records zones Fr Dir) A _ _ _ _ Tail a0 (fun p len Z=>Away ad p len A Z)).
+ cbn [eval loc];rewrite Row;reflexivity.
+ unfold has_word;rewrite Local by discriminate;exact Off.
+ unfold has_word;rewrite Local by discriminate;exact Width.
+ unfold has_word;rewrite Local by discriminate;exact Id.
Qed.
End Qz19fe.

Module Qz19ff.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1607 Qz1661 Qz1665 Qz1666 Qz160e Qz1603 Qz166b Qz166d Qz1a0 Qz81e Qz81b Qz9b Qz819 Qz3c6 Qza12 Qz1446 Qz19e8 Qz19f9 Qz12c Qzb.
Import Parameters SourceSemantics.
Open Scope N_scope.

Theorem storage_index_ownership_transfer {F} X Y(origin s t:state 64 F)hp top rows R out dir ks ns ord half parts records zones:
xgroup_inv X origin s hp rows R out ->private_storage_apart rows R records zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->sourceBase<=w2n dir ->
accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n a,prot_regions rows R (fun _ _=>False)b n ->contained_word b n a ->memory t a=memory s a) ->
(forall b n a,table_segment dir ks ns ord (2*half)24 b n ->contained_word b n a ->memory t a=memory s a) ->
x_separated Y top rows R ->
separated_segments (prot_regions rows R Y) dir 24 ks ns ord(2*half) ->
storage_scan_ownership Y t dir out top parts records zones.
Proof.
intros ((G & _ & _) & Reg) Private Acc Low AT H Al Span Dom Byte Name Keep Table Sep DirSep.
assert(Empty:xgroup_state (fun _ _=>False) s s hp rows R).
{ split;[exact G|split;intros b n Bad;contradiction]. }
pose proof(xgroup_prot_frame (fun _ _=>False) s s t hp top rows R Empty (proj1 Span)Dom Byte Keep)as After.
exists t,rows,R;split;[split|split;[|exact Private]].
- split;[exact(proj1 After)|split;[exact Sep|intros b n a O W;reflexivity]].
- apply(regions_kept s t hp top R out Reg H Al Span);intros b n a L C;exact(Keep b n a(or_introl L)C).
- split;[rewrite Name;exact Acc|split;[exact Low|]];apply(accounts_at_elim t top dir _ _ ks ns ord half).
exact(accounts_at_frame s t hp top dir _ _ _ _ ks ns ord half AT (proj1 Span) Dom Byte Table DirSep(fun _ V=>V)).
Qed.
End Qz19ff.
