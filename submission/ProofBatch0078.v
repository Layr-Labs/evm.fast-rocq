From Candidate Require Import ProofBatch0069 ProofBatch0053 ProofBatch0046 ProofBatch0044 ProofBatch0051 ProofBatch0040 ProofBatch0006 ProofBatch0000 ProofBatch0002 ProofBatch0012 ProofBatch0003 ProofBatch0011 ProofBatch0039 ProofBatch0077 ProofBatch0068 ProofBatch0066 ProofBatch0056 ProofBatch0067 ProofBatch0054 ProofBatch0057 ProofBatch0034 ProofBatch0014 ProofBatch0022 ProofBatch0018 ProofBatch0021 ProofBatch0023 ProofBatch0055 ProofBatch0036 ProofBatch0061 ProofBatch0038 ProofBatch0029 ProofBatch0020 ProofBatch0001 ProofBatch0013 ProofBatch0070 ProofBatch0033 ProofBatch0042 ProofBatch0045 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0052 ProofBatch0004 ProofBatch0035 ProofBatch0008 ProofBatch0037 ProofBatch0050 ProofBatch0043 ProofBatch0032 ProofBatch0025 ProofBatch0005 ProofBatch0075 ProofBatch0010 ProofBatch0049 ProofBatch0058 ProofBatch0072 ProofBatch0065 ProofBatch0074 ProofBatch0060 ProofBatch0071 ProofBatch0009 ProofBatch0076 ProofBatch0019 ProofBatch0073 ProofBatch0026 ProofBatch0047 ProofBatch0048 ProofBatch0064 ProofBatch0059 ProofBatch0062.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qz1980.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1562 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz197f.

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
End Qz1980.

Module Qz1981.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1551 Qz1550 Qz154e Qz14e8 Qz14e7 Qz14be Qz14f2 Qz151c Qz14e9 Qz13e7 Qzeb7 Qz14f0 Qz1444 Qzd77 Qzd6b Qzd6a Qzd62 Qz9fd Qzd60 Qz9f7 Qz67b Qz162 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b5 Qz6b0 Qz1 Qzdb Qz5 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.

Import Qz155b Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980.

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
End Qz1981.

Module Qz1982.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzde9 Qzde8 Qzd77 Qzd6b Qzeb7 Qz1557 Qzd6a Qzd62 Qz13e7 Qz1551 Qz17.
Open Scope N_scope.

Import Qz155d Qz1932 Qz197e Qz1980 Qz1981.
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
Import Qz1551 Qz1550 Qz154e Qz14e8 Qz14e7 Qz14be Qz14f2 Qz151c Qz14e9 Qz13e7 Qzeb7 Qz14f0 Qz1444 Qzd77 Qzd6b Qzd6a Qzd62 Qz9fd Qzd60 Qz9f7 Qz67b Qz162 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b5 Qz6b0 Qz1 Qzdb Qz5 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.

Import Qz155b Qz1932 Qz197e Qz1980 Qz1981.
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
End Qz1982.

Module Qz1983.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qzdea Qzf0b Qz1552 Qzd6c Qzc30 Qz183 Qzdb Qz9f7 Qz9fd Qzc2d Qz162 Qz14e8 Qz1550 Qz14f3 Qz13e7 Qz17.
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
Import Qz455 Qzf3f Qz456 Qz1c2 Qz44c Qz453 Qz454 Qz2c3 Qzf3a Qz7f Qz25f Qz1b Qz1c5 Qz1 Qzdb Qz155d Qzd77 Qzde9 Qzd6b Qzd62 Qz13e7 Qzeb7 Qz1551 Qz162 Qz2a5 ProtectedGlobal Qz2f5 Qz50 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz197d Qz1983 Qzf0b Qz1552.
Theorem reusable_root_finish {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
has_word s(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qz455.epilogue_call,s)=(None,ep) ->state_frame ep=state_frame s) ->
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
End Qz1984.

Module Qz1985.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1570 Qz1574 Qz1576 Qz157e Qz14f7 Qz154e Qzd6a Qzd62 Qze77 Qz9e0 Qz4b9 Qz4c6 Qze7a Qzebc Qzec7 Qzec6 Qz1149 Qzdb Qz2e4 Qz4ab Qz5f5 Qz3a5 Qz2a3 Qzdfe Qz29d Qz60f Qz2a0 Qz50 Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz1586 Qz1587 Qz1588 Qz158c Qzd8a Qz437 Qz1c8 Qz797 Qzd6b Qzd77 Qzd68 Qz1562 Qze9c Qz1583 Qz1551 Qz183 Qze89 Qzebb Qz6de Qz941 Qz46.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz158e Qzdc9 Qz436 Qzdfe Qz9ff.
Import Qz158f Qze5 Qz158b Qzd8a Qze01 Qz38f Qz4b.
Import Qz1590 Qz31c Qz15a8 Qz1599 Qzcdb Qz156a Qz147d Qz1595.
Import Qz15b7 Qz15b8 Qzeb7 Qz1bf Qz1c5.
Import Qz1552 Qzf0b.
Import Qz15b9 Qz1984 Qz44c Qz7f.
Definition simple_root_finish {F}(s:state 64 F):=
eval s kind_test=Some(ValWord(n2w 1)) /\(eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) \/
exists saved,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Import Qz13e9 Qz1982 Qz1980 Qz151c.
Import Qz13e7 Qzd62 Qze5.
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
End Qz1986.

Module Qz1987.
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
Import Qz3 Qz5 Qz46 Qz4c Qz4d Qz1b Qz2a0 Qzd01 Qz1 Qzcf4 Qz9f2 Qz4b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz8c Qzd02 Qzd20 Qz17 Qz5 Qz51.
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
End Qz1987.

Module Qz1988.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz159 Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz7fa Qz39b Qzcd2 Qzbeb Qz3d.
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
End Qz1988.

Module Qz1989.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Import Qz516 Qzcff Qz9b5 Qzd20 Qz1987 Qzce6 Qz996 Qz19d Qzc6c Qz1a3 Qz3a8.
Definition after_history_route:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route after_history_route (path_mark[declaration_tail;declaration_tail]block_tx_spine) after_history after_ancestor.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem after_history_transaction_spans {F}(start s t:state 64 F) pl bs n lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start after_history s ->follows_route after_history_route after_history s after_ancestor t ->lower<=clock t ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n sponge_frontier<=w2n pl ->
allocated_through(w2n bs+72)(globals s) ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
memory s(pl+n2w 40)%w=Word(n2w n) ->decoded_tx_spans s pl bs ->
has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans t pl bs /\allocated_through(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front (hp & Ptr & Low & High) Pl Ntx Count Rows.
pose proof(route_reaches _ _ _ _ _ Path)as To.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & _ & <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as <-.
assert(Fresh:evaluate(Qz996.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(history_ancestor_call,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached Qz1d.entry_call start Qz996.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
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
rewrite(Qz2a5.preserves_key_sound (strlit "heap_ptr") 3 (strlit "track_ancestor_access") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);exact End.
Qed.
End Qz1989.

Module Qz198a.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Import Qzcff Qz9b5 Qzd20 Qz1987 Qz996 Qz19d Qzc6c Qz1a3 Qz3a8.
Import Qzfd7 Qzce4 Qzcdb Qzce5 Qzce6 Qz516.
Definition system_return_site (p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "lasth")
|Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _) _))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access")
|_=>false end.
Theorem system_continuation_floor {F}(start t:state 64 F) lower site:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(site=after_beacon \/site=after_history) ->reached Qz1d.entry_call start site t ->lower<=clock t ->
exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\heap_ptr_at t hp /\w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros M B U P [->| ->] Site Cut;
eapply(block_record_at_observer system_return_site _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End Qz198a.

Module Qz198b.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Import Qz516 Qzcff Qz9b5 Qzd20 Qz1987 Qzce6 Qz996 Qz19d Qzc6c Qz1a3 Qz3a8.
Import Qz198a Qzfd7 Qz1830 Qz1988 Qz1837 Qz1989 Qzce4 Qzcdb Qzce5 Qzd4b Qzcda.
Definition system_input_rows {F}(s:state 64 F) pl bs n:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans s pl bs.
Definition system_call_input_frame {F}(start:state 64 F) lower:=forall call (s t:state 64 F) pl bs n arr,
(call=beacon_call \/ call=history_call) ->reached Qz1d.entry_call start call s ->
evaluate(call,s)=(None,t) ->lower<=clock t ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->system_input_rows s pl bs n ->
memory s(pl+n2w 32)%w=Word arr ->owned_below(input_table_frame pl arr n(memory s))bs ->
holds(input_table_frame pl arr n(memory s))(memory t).

Local Lemma return_system_rows {F}(start:state 64 F) lower call s t pl bs n:
mapped start ->system_call_input_frame start lower ->(call=beacon_call \/call=history_call) ->
reached Qz1d.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->
system_input_rows s pl bs n ->allocated_through(w2n bs+72)(globals t) ->system_input_rows t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block & Floor & Count & Rows).
pose proof Rows as(Room & arr & cnt & A & C & Small & After & Size & Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A (input_table_owned_before pl arr bs n Room After Size (memory s)))as Keep.
destruct(input_table_frame_endpoints s t pl arr n bs A Count Bound Rows Keep)as(Ct & Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(run_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run);exact Block end.
Qed.
Definition system_pair_route:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route system_pair_route (path_mark[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]block_tx_spine) beacon_call_site after_history.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma table_stops_before_buf {F}(s:state 64 F) rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi & _ & Gap & _ & T);specialize(IH hi T);lia]. Qed.
Theorem initialized_history_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock site ->
reached Qz1d.entry_call start after_history site ->system_call_input_frame start lower ->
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
assert(AtC:reached Qz1d.entry_call start history_call_site c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached after_beacon a after_history t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached Qz1d.entry_call start after_beacon a)by(eapply reached_child;[exact Visit|exact E1]).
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
End Qz198b.

Module Qz198c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qzf Qz46c Qzc7f Qzc79 Qzc80 Qzc87 Qz31 Qz1a3.
Definition iteration_input_bounded {F}(s:state 64 F) :=
exists arr n j pl (base:word 64),
has_word s(strlit "ptxs")arr /\has_word s(strlit "i")(n2w j) /\j<n /\
descriptors_below_payload s arr n pl /\guest_arenas s /\heap_ptr_at s base /\w2n pl<=w2n base.
Definition iterator_table {F}(s:state 64 F) arr n pl:=
descriptors_below_payload s arr n pl /\exists hp,heap_ptr_at s hp /\guest_arenas s /\w2n pl<=w2n hp /\w2n arr+16*n<=w2n hp.
End Qz198c.

Module Qz198d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qzf Qz46c Qzc7f Qzc79 Qzc80 Qzc87 Qz31 Qz1a3.
Import Qzc7e Qz4be Qz436.
Definition payload_pointer_decl:=Dec(strlit "ptxs") One (panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))index_site.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]block_tx_spine payload_pointer_decl (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma declared_state {F} k sh e q (s u:state 64 F):
child_run (Dec k sh e q)s q u ->exists v,eval s e=Some v /\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem initial_transaction_pointer {F}(start init:state 64 F):
mapped start ->reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists s,reached Qz1d.entry_call start payload_pointer_decl s /\memory init=memory s /\globals init=globals s /\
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
Import Qz198c.
End Qz198d.

Module Qz198e.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Import Qz516 Qzcff Qz9b5 Qzd20 Qz1987 Qzce6 Qz996 Qz19d Qzc6c Qz1a3 Qz3a8.
Import Qz1988 Qz1837 Qz1989 Qzce4 Qzcdb Qzce5 Qzd4b Qzcda.
Import Qz198b Qz198c Qz198d.
Definition transaction_pointer_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma transaction_pointer_arenas {F}(start t:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start payload_pointer_decl t ->lower<=clock t ->guest_arenas t.
Proof.
intros M B U P Visit Cut;eapply(paired_source_arena transaction_pointer_mark start t payload_pointer_decl lower);try eassumption;try reflexivity.
Qed.
Definition installed_input_array {F}(start:state 64 F) arr n pl:=exists t (bs:word 64),
reached Qz1d.entry_call start payload_pointer_decl t /\has_word t(strlit "pl")pl /\
has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr /\n<1073741824 /\
w2n sponge_frontier<=w2n pl /\w2n pl+136<=w2n bs /\w2n arr+16*n<=w2n bs /\decoded_tx_spans t pl bs.
End Qz198e.

Module Qz198f.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz159 Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1830 Qzc6c Qz2f5.
Import Qz19d Qz16cf Qzd44 Qz182e Qzd2f Qz1832 Qz1831 Qz198e Qz198d.
Local Lemma execute_si_digit_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start execute_suffix t ->has_word t(strlit "si")si ->digit_workspace_before start si.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & _ & Gap & Obj & _).
destruct(ProofBatch0075.Qz1833.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup)(proj1 M) Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:has_word c(strlit "si")si)by(unfold has_word in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_digit_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End Qz198f.

Module Qz1990.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz159 Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1830 Qzc6c Qz2f5.
Import Qz19d Qz16cf Qzd44 Qz182e Qzd2f Qz1832 Qz1831 Qz198e Qz198d.
Import Qz93e Qz516 Qz1834 Qz198f.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
apply(output_payload_after_digit_workspace input ctxt s0 k lower out pl D U P R);[pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia|].
unfold has_word in Pl|-*;rewrite <- (preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path);exact Pl.
Qed.
Theorem pointer_nibble_before_payload input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->input_nibble_order start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
destruct(initialized_output_spans input ctxt s0 k out lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) R)as(p0 & _ & _ & _ & _ & Nibble & _ & Bind & _).
unfold has_word in Pl,Bind;rewrite(preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path),Bind in Pl;injection Pl as <-;exact Nibble.
Qed.
End Qz1990.

Module Qz1991.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz1827 Qz1837 Qz31c Qz46 Qz17e3 Qz1830.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1821 Qz183b Qz17f7 Qz10c0 Qzc7e Qzd24.
Import Qz183d Qz184a Qz1849 Qz10a8 Qzd4b Qz14f7 Qz184b.
Import Qz184c Qz181d.
Import Qz185d Qzd5e Qzc2f Qz112e Qzd63.
Import Qz198f Qz10df Qz10d9 Qz4be Qz4bf Qz29d Qzc82 Qz516 Qz10de Qzd2f.
Import Qz4da Qz1990.
Definition output_to_first:=spine_route beacon_site_mark output_init.
Example beacon_payload_route:unique_route output_to_first beacon_site_mark output_init beacon_call_site /\
preserved_slot_route(strlit "pl")output_to_first output_init=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem beacon_payload_digits input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->digit_workspace_before start pl.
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
End Qz1991.

Module Qz1992.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz455 Qzf3f Qz456 Qz1c2 Qz44c Qz453 Qz454 Qz2c3 Qzf3a Qz7f Qz25f Qz1b Qz1c5 Qz1 Qzdb Qz155d Qzd77 Qzde9 Qzd6b Qzd62 Qz13e7 Qzeb7 Qz1551 Qz162 Qz2a5 ProtectedGlobal Qz2f5 Qz50 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz197d Qz1982 Qz1980 Qz1932 Qz2ff Qz1911 Qz1985 Qz13e8 Qze5f Qz166d Qz13e5 Qz2f5 Qz456 Qzf3f Qz7f Qz1c2 Qz1bf Qz1c5 Qz2a3.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1992.

Module Qz1993.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz18fe Qz45b Qz50 Qzedc Qz7f Qz1902 Qz1a2.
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
End Qz1993.

Module Qz1994.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz18fe Qz45b Qz50 Qzedc Qz7f Qz1902 Qz1a2.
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
End Qz1994.

Module Qz1995.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz18fe Qz45b Qz50 Qzedc Qz7f Qz1902 Qz1a2.
Import Qz1993 Qz1994.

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
End Qz1995.

Module Qz1996.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz18fe Qz45b Qz50 Qzedc Qz7f Qz1902 Qz1a2.
Import Qz1995.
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
End Qz1996.

Module Qz1997.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import asm.
Import panLang.
Import Qz7f Qz4d Qz25f Qz2c0 Qz1c6 Qz1c1 Qz2c3 Qz46 Qz4c Qz44c Qzc Qz10 Qz2c4 Qz1c2 Qz250.
Import lemmas.
Import Qz159 Qz1a5 Qz3e Qz60 Qz3c Qz11.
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
End Qz1997.

Module Qz1998.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import asm.
Import panLang.
Import Qz7f Qz4d Qz25f Qz2c0 Qz1c6 Qz1c1 Qz2c3 Qz46 Qz4c Qz44c Qzc Qz10 Qz2c4 Qz1c2 Qz250.
Import Qz1997.
Lemma stopped_root_tail {F}(u fin:state 64 F) rest:
has_word u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u /\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(frame_loop_enter _ On)as(w & Guard & NZ & _).
cbn[frame_guard eval]in Guard;rewrite Off in Guard;injection Guard as <-;contradiction NZ;reflexivity.
Qed.
End Qz1998.

Module Qz1999.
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
Import Qz7e Qz19d Qz50 Qz3 Qz5 Qze6 Qz8c Qz1a2 Qz38f Qz6d2 Qz2a0 Qz131 Qz1 Qz17 Qz4d Qz4c Qz46 Qz1a3 Qzd8a Qzd89 Qzdce Qz9e1 Qz9e0 Qz9df.
Open Scope N_scope.
Import Parameters.
Import Qz1d Qz199 Qzf3b Qze01 Qz260 Qz3c Qz1c1 Qz3a5 Qz390 Qze7c Qz469 Qzf3c Qzf3d Qz22 Qz60f Qz5f2 Qz2ff Qz9d6 Qz5f Qz2f7 Qz17.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf3e Qzf3a Qz455 Qz63 Qz49 Qz7f.
Import Qzc Qz10 Qz11 Qz25f Qz8f Qz7d.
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
{ unfold restore_loop;rewrite source_work_unfold;cbn[work_layer];unfold Qzf.enters_loop;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.

Import Qz18a Qz170 Qzf3f.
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

Import Qz1c5 Qz250 Qz1bf Qz6f Qz159 Qz1c2 Qz1c6 Qz60 Qz1b.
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

Import Qzf41 Qz44c.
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
End Qz1999.

Module Qz199a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz1912 Qz197d Qz1998 Qz2c0 Qz1997 Qz250 Qz1c1 Qz3c Qz1999.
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
assert(Same:forall ep,evaluate(Qz455.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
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
End Qz199a.

Module Qz199b.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz18fe Qz45b Qz50 Qzedc Qz7f Qz1902 Qz1a2.
Import Qz1996 Qz1c5 Qz250 Qz1bf Qz1c2 Qz1c1.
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
End Qz199b.

Module Qz199c.
Import Qz2a5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz18fe Qz45b Qz50 Qzedc Qz7f Qz1902 Qz1a2.
Import Qz1996 Qz199b Qz1c5 Qz250 Qz1bf Qz1c2 Qz1c1 Qz2df Qz2d9.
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
End Qz199c.

Module Qz199d.
Import Qz199c.
Import Qz2a5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz18fe Qz45b Qz50 Qzedc Qz7f Qz1902 Qz1a2.
Import Qz1996 Qz199b Qz1c5 Qz250 Qz1bf Qz1c2 Qz1c1 Qz2df Qz2d9 Qzed0 Qz2b2 Qzd8a Qz950 Qzf41 Qz44c Qz2f5 Qz17.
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
End Qz199d.

Module Qz199e.
Import Qz1996.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz1912 Qz197d Qz1998 Qz2c0 Qz1997 Qz250 Qz1c1 Qz3c Qz1999.
Import Qz199a Qz199d Qz199b Qzef9 Qz2df Qz461 Qzd8a.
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
End Qz199e.

Module Qz199f.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz1986 Qz1980 Qzd6b Qzd62 Qz151c Qz1982 Qz166d Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz199e Qz199a Qz25f Qz2c3 Qzd8a Qz2a3 Qze5f Qz199b Qz2b2.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.







End PairedDispatch.
End Qz199f.

Module Qz19a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz2d9.
Import Qz1986.
Import Qz2b2.
Import Qzc.
Import Qz10.
Import Qz22.
Import Qz1991.
Import Qz156d.
Import Qz14f7.
Import Qzcdb.
Import Qz60f.
Import Qz1a3.

Import Qz2cd.
Import Qzd8a.
Import Qz191a.
Import Qz455 Qzf3f Qz456 Qz1c2 Qz44c Qz453 Qz454 Qz2c3 Qzf3a Qz7f Qz25f Qz1b Qz1c5 Qz1 Qzdb Qz155d Qzd77 Qzde9 Qzd6b Qzd62 Qz13e7 Qzeb7 Qz1551 Qz162 Qz2a5 ProtectedGlobal Qz2f5 Qz50 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz197d Qz1982 Qz1980 Qz1932 Qz2ff Qz1911 Qz1985 Qz13e8 Qze5f Qz166d Qz13e5 Qz2f5 Qz456 Qzf3f Qz7f Qz1c2 Qz1bf Qz1c5 Qz2a3.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1992 Qz1911 Qz2c3 Qz843 Qzdb.

(* The tx+40 table floor carried for P5. *)
Definition tx40_floor {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(load_table(memory s)tx 40).

(* placed_beacon_driver_pair with an extra memory predicate Q carried through the driver; the
   original is the instance Q := True. *)




(* placed_beacon_driver_priced with the extra predicate Q; the blob dispatch (opcode 74) keeps Q as a
   separate obligation. *)




Import Parameters.
Import Qz199f Qz199e Qz199a Qz13e8.
(* paired_quoted_driver / paired_settled_driver with the extra predicate Q. *)
End Qz19a0.

Module Qz19a1.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qz161.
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
End Qz19a1.

Module Qz19a2.
Import Qzd6b Qzd67 Qzde9.
Import Qz9ec.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdfe.
Import Qz1135 Qz10f1 Qz1136 Qzce4 Qz9b6.
Import Qz19a1 Qzefb Qzd6c Qz161 Qz843 Qz1137.
Definition message_warm_order {F}(s:state 64 F)msg:=
w2n msg+176<=w2n(load_table(memory s)msg 152) /\w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160).
Lemma initialized_message_warm_order input ctxt s0 k wrapper msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start system_route wrapper ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock wrapper ->has_word wrapper(strlit "m")msg ->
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
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->guard en.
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
End Qz19a3.

Module Qz19a4.
Import Qzd62.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd6a Qzd63 Qzd64 Qzd66 Qz9fd Qzd6c Qz889 Qzc30 Qz6b5 Qz162 Qz9fa Qz9f7 Qz67b Qzd60 Qz972 Qz973 Qzd54 Qzd5c Qz3 Qz1 Qz7e Qzefd Qz17 Qzdb Qz6b0 Qz22 Qz2ff Qz19b Qz7f Qz4b.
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
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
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
Import Qzc2f.
Import Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.
Import Qzd62.
Import Qzd63 Qzc30 Qz9fd Qz9ec Qzd6c Qz67d Qz9fc Qz67b Qz66d Qz4b.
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
End Qz19a4.

Module Qz19a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz1827 Qz1837 Qz31c Qz46 Qz17e3 Qz1830.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1821 Qz183b Qz17f7 Qz10c0 Qzc7e Qzd24 Qzc2f Qzd5e.
Import Qz184e Qzc30 Qz1444 Qz1822 Qz9fd Qz6b0 Qzc2d Qz6b1 Qz6b5 Qz4b.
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
reached Qz1d.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start beacon_call_site b ->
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
reached Qz1d.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
block_receipt_rows first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(beacon_initial_block_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)
as(Low & Initial & Bound);exact(initial_block_receipt_rows first bs bo arr Low Initial Bound).
Qed.
End Qz19a5.

Module Qz19a6.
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
Import Qz5 Qz3 Qz7e Qz17 Qz1d Qz2ff Qz19b Qz1a3 Qz4da Qzc7f Qz10dc Qz1c8 Qz1c7 Qz4be Qz191 Qz51 Qz511 Qz52.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition systems_to_loop:=spine_route block_tx_spine first_system_site.
Example systems_loop_route:unique_route systems_to_loop block_tx_spine first_system_site (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem systems_before_loop {F}(start initial:state 64 F):
mapped start ->reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)initial ->
exists first,reached Qz1d.entry_call start first_system_site first /\
follows_route systems_to_loop first_system_site first (Seq tx_loop tx_loop_tail)initial.
Proof. intros M At;exact(recover_route _ _ _ _ start initial systems_loop_route (proj1 M) At). Qed.
Import Qz511 Qz52.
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
End Qz19a6.

Module Qz19a7.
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
Import Qz14f7 Qz14f5 Qz173a Qzd46 Qz173b Qzd22 Qzd20 Qz1c7 Qz1a2 Qz93e Qzdb Qz162 Qz46 Qz1 Qz2ff Qz17 Qz1d Qz5 Qz3 Qz19d Qz7e Qz1a3 Qz31c Qz60f Qz9ff Qza01 Qzd5c Qzd24 Qz40a Qz12f1 Qz14f3 Qz14be Qz14ef Qz50 Qzd02 Qz684 Qz8c Qz9b4 Qz431 Qzce6 Qzce5 Qzce4 Qz996.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz184e Qz14f5 Qz184f Qz1822 Qz6b5 Qzc2d Qzc30 Qz1444 Qz9fd Qzd66 Qzd60 Qz1433 Qz1443 Qz67b Qz39b.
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
{ eapply (ProofBatch0068.Qz14f5.keep_block_slots s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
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
End Qz19a7.

Module Qz19a8.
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
Import Qz5 Qz3 Qz7e Qz17 Qz1d Qz2ff Qz19b Qz1a3 Qz4da Qzc7f Qz10dc Qz1c8 Qz1c7 Qz4be Qz191 Qz51 Qz511 Qz52.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19a6 Qz17d5 Qz31c Qz1a2 Qz112e Qzce4.
Local Abbreviation loop_entry:=(Seq tx_loop tx_loop_tail).
Local Example distinct_systems_to_loop:route_distinct systems_to_loop first_system_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem unique_transaction_loop_entry {F}(start u v:state 64 F):
mapped start ->reached Qz1d.entry_call start loop_entry u ->
reached Qz1d.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(systems_before_loop start u M A)as(b & R & P).
destruct(systems_before_loop start v M B)as(c & S & Q).
assert(E:b=c)by(exact(unique_beacon_call_state start b c (proj1 M) R S));subst c.
exact(follows_det _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M R)) distinct_systems_to_loop P Q).
Qed.

Theorem transaction_loop_entry_cut {F}(start en init:state 64 F) lower:
mapped start ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
reached Qz1d.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(reached_transaction_history_path start en M At)as(i & head & j & ls & rv & ret & I & P & _).
rewrite <-(unique_transaction_loop_entry start i init M I R).
exact(N.le_trans _ _ _ T (path_clock_bound _ _ _ _ P)).
Qed.
End Qz19a8.

Module Qz19a9.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz1d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e Qz1740.
Open Scope N_scope.

Definition block_environment_rows {F}(s:state 64 F) bs bo:=
represented_rows s bs (fun items=>forall row,List.In row items ->apart_from(environment_gap bs bo)row).

Theorem decoder_environment_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr ws rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->combined init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->combined u ->combined v) ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->combined en.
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

Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz17e3 Qz5 Qz3.
Lemma initial_environment_rows {F}(s:state 64 F) bs bo:
sourceBase<=w2n bs ->initial_block_tables s bs ->block_environment_rows s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k (-> & ->) Seg.
pose proof(initial_block_receipt_rows s bs (block_key_address bs) bo Low Init (N.le_refl _) hp items Bind Ready row In x k Seg)as Apart.
unfold segment_apart,receipt_region_size in *;lia.
Qed.




Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.




Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz19a9.

Module Qz19aa.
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
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition block_decode_site(p:prog 64):=match p with DecCall _ _ f _ (Seq Skip (Seq (Call _ g _) _))=>bool_decide(f=strlit "decode_transaction") && bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:
forallb(cut_entry alloc_output_mark block_decode_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark block_decode_site before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark block_decode_site before_block_output tx_iteration=false /\
forallb(excluded_entry block_decode_site Qz5da.writer_family)(functions guestAst)=true /\
excludes_site block_decode_site Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry block_decode_site clear_family)(functions guestAst)=true /\excludes_site block_decode_site clear_family clear_output=true /\
block_decode_site output_init=false /\block_decode_site(Seq clear_output output_tail)=false /\block_decode_site tx_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem iteration_record_frontier {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start tx_iteration s ->lower<=clock s ->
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
End Qz19aa.

Module Qz19ab.
Import Qz1.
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
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19aa Qzc7f Qzc79 Qz9ff Qz6e2 Qzf Qz31c Qz2f5.
Import Qz1c8 Qzc7a Qzc7c Qz4be Qz46c Qz3a6.
Import Qz10f4.
Definition previous_slot_writes {F}(start:state 64 F)lower bo off limit:=
forall initial head j finish en z rv,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)initial ->
earlier_transactions initial head j ->N.of_nat j<limit ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,finish) ->reached tx_iteration(dec_clock head)tx_body en ->
has_word en(strlit "index")(n2w(N.of_nat j)) ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.


Theorem prior_slots_on_loop_prefix {F}(start initial head:state 64 F) j lower bo off limit:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->previous_slot_writes start lower bo off limit ->
reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached Qz1d.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->previous_slot_writes start lower bo off i ->
reached Qz1d.entry_call start tx_body en ->has_word en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->
exists initial,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail) initial /\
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
assert(Visit:reached Qz1d.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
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
End Qz19ab.

Module Qz19ac.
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
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19aa Qz10b9 Qz10bb.
Import SourceSemantics.


Import Qz1.

Import Qzc7f Qzc79 Qz31c.
Import Qz1c8 Qzc7a Qzc7c Qz4be Qz46c Qz3a6.
Import Qz10f4.
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1d.
Import Qz19aa Qz10b9 Qz10bb.
Import Qzf Qz99a Qz2f5 Qz6e2 Qzd21 Qz451 Qz1a3 Qz9ff Qzcef Qzced.
Import Qz19ab.

Example environment_name_checked:forallb(Qz2f5.entry_ok(strlit "be")outside_block_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

(* a word below the block state survives the transaction decoder into the reached process_transaction entry *)
Theorem transaction_entry_word input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
exists iter,reached Qz1d.entry_call start tx_iteration iter /\reached tx_iteration iter tx_body en /\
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
reached Qz1d.entry_call start tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.

(* as IterationDecoderOperand.iteration_decoder_preserves_operand, for any cell below the block output record *)
Theorem iteration_decoder_below_output input ctxt s0 k s t lower bo target work:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start tx_iteration s ->lower<=clock s ->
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->returning_environment_word start lower ->
reached Qz1d.entry_call start tx_loop initial ->earlier_transactions initial head j ->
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->returning_environment_word start lower ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
exists initial,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail) initial /\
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
assert(Visit:reached Qz1d.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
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
End Qz19ac.

Module Qz19ad.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qz184e Qzc30 Qz183 Qz9fd Qz9f7 Qz67b Qzdb Qz39b Qz183e Qz28a Qz249 Qz191 Qz248 Qzd95 Qz9ff Qz5f6 Qz1a3 Qz7e Qz50 Qz19b Qz5f5 Qzfe3.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz2a0 Qz1740 Qz173e.
Open Scope N_scope.

Import finite_map.
Import string.
Import mlstring.
Import Qz1843 Qz10a4.
Import Qz184f Qz19ac Qz2f5 Qzfd7.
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
End Qz19ad.

Module Qz19ae.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz1822 Qz19a4 Qz9fd Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6 Qz7e.
Import Qz65a Qz51 Qz52 Qz19ad Qz659 Qz5f7 Qz8c.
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
End Qz19ae.

Module Qz19af.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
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
End Qz19af.

Module Qz19b0.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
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
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_htab_union_into)start ->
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

Import Qz464 Qz19ad Qz19ae.



(* htab_get is an arithmetic reader (htab_find_leaf's Break included), so it keeps the rows *)



(* merge_writer_rows with the htab_get case discharged *)
End Qz19b0.

Module Qz19b1.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Definition merge_gap(bs arr:word 64)(b:word 64)(n:N):Prop:=b=block_key_address bs /\ n=receipt_region_size(block_key_address bs)arr.
Definition ts_keepers f:=negb(existsb(fun k=>bool_decide(f=strlit k))["state_init";"state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";
"process_general_purpose_requests";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example union_keeps_records:
forallb(Qz2f5.entry_ok(strlit "ts")ts_keepers)(functions guestAst)=true /\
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

Definition same_shape(x y:table_instance):=Qz9fd.table_address x=Qz9fd.table_address y /\table_bytes x=table_bytes y /\Qz9fd.table_stride x=Qz9fd.table_stride y.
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
mapped initial ->reached Qz1d.entry_call initial(direct_union off)s ->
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
assert(Root:reached Qz1d.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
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
reached Qz1d.entry_call initial(Seq(direct_union off)tail)s ->child_run(Seq(direct_union off)tail)s r u ->
r=tail ->tail<>direct_union off ->reached Qz1d.entry_call initial(direct_union off)s /\evaluate(direct_union off,s)=(None,u).
Proof.
intros At E -> Ne;split;[eapply reached_child;[exact At|apply seq_left_run]|].
inversion E;subst;first[assumption|exfalso;apply Ne;congruence|exfalso;apply Ne;reflexivity].
Qed.

(* the five top-level unions of merge_tx_into_block keep top_state *)
Theorem top_unions {F}(initial x y:state 64 F) hp owns bs ts arr old others:
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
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

Import Qz65a Qz82e Qz2a0 Qz3c Qz659 Qz50 Qz131.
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

Import Qz68d Qz516.
(* the storage-loop invariant: top_state, and every value stored in the block storage outer table
   (bs+32) and in the transaction storage outer table (ts+32) is the address of a grouped table *)
Definition member_value(others:list table_instance)(v:word 64):=exists q,List.In q others /\Qz9fd.table_address q=v.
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
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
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
End Qz19b1.

Module Qz19b2.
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
Import Qz174d Qz1751 Qz1752 Qz154c Qz146a.
Import Qz1753 Qz1754 Qz1599.
Theorem scan_vector_word_frame {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call en ->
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
End Qz19b2.

Module Qz19b3.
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
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz2f5 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Definition account_scan_remaining_calls:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=listed_builder_call account_scan_remaining_calls f || listed_builder_call(map fst account_vector_targets) f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>listed_builder_call scan_readers f ||account_scan_writer f)account_scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz19b3.

Module Qz19b4.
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
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qzd62 Qz150d Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz174d Qz1751 Qz1752 Qz154c Qz146a.
Import Qz1753 Qz1754 Qz1599.
Import Qz18b4 Qz18cc Qz175c Qz1759 Qz1531 Qz13e7 Qz1755 Qz2f5 Qz1443 Qz1757 Qz1553 Qz14f3.
Theorem scan_vector_index_separation {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call en ->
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
End Qz19b4.

Module Qz19b5.
Import Qzd62.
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
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18b6 Qz18b5 Qzd78.
Import Qz18b4.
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
End Qz19b5.

Module Qz19b6.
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
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz1757.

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
End Qz19b6.

Module Qz19b7.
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
End Qz19b7.

Module Qz19b8.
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
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz19b6.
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
End Qz19b8.

Module Qz19b9.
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
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz6b0 Qz1753 Qz18cc Qz18b4.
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
End Qz19b9.

Module Qz19ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1435 Qzd65 Qz6b5.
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
End Qz19ba.

Module Qz19bb.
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
Import Qz19ba Qz1753.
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
End Qz19bb.

Module Qz19bc.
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
Theorem storage_allocation_runtime {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial alloc_body s ->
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
(run_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init)(alloc_body,s)C(proj1 storage_alloc_globals)_ _ Run)
(run_keeps_key _ _ (proj1 message_transaction_pointer)(alloc_body,s)C(proj2 storage_alloc_globals)_ _ Run) D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b & n & O & W);exact(Words b n a O W).
Qed.
End Qz19bc.

Module Qz19bd.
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
End Qz19bd.

Module Qz19be.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
End Qz19be.

Module Qz19bf.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1653 Qz49 Qz1652 Qz164f Qz15f7 Qz9fd.
End Qz19bf.

Module Qz19c0.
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
Import Qz39b Qz142a Qz4c1 Qz19bd.
Import Qz15ec Qz164a Qz15f7 Qz832 Qz161 Qz599 Qzd7e Qzdeb Qz66d Qz1431 Qz13de.
Import Qz13e1 Qz142b.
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
End Qz19c0.

Module Qz19c1.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1653 Qz49 Qz1652 Qz164f Qz15f7 Qz9fd.
Import Qz1466 Qz1465 Qz39b Qz13e1 Qz2f4 Qz4c1 Qz5f7 Qz60 Qz68d Qz142b Qz13d7 Qzfe4 Qz183.


Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
End Qz19c1.

Module Qz19c2.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1653 Qz49 Qz1652 Qz164f Qz15f7 Qz9fd.
Import Qz1466 Qz1465 Qz39b Qz13e1 Qz2f4 Qz4c1 Qz5f7 Qz60 Qz68d Qz142b Qz13d7 Qzfe4 Qz183.
Import Qz634 Qz5da Qz5db Qz5d9 Qz5f9 Qz63d Qz19c0 Qz19c1 Qz15ec Qzefd Qz14e7 Qzd6c Qz13de Qz15c2.
Local Definition new_list_entry(p:prog 64):=match p with
|DecCall l One f [Const w] _=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24)
|_=>false end.
Local Example tail_floor_checks: output_tail_floor_check after_ensure=true /\
forallb(excluded_entry new_list_entry Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz19c2.

Module Qz19c3.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19be Qz19bf Qz19c2 Qz14e8 Qz1431 Qz14e7 Qz1427 Qz39b Qz164f Qz9fd Qz2f5.
Definition directory_read_assertion {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones):heap_assertion.
Proof.
set(read:=fun a=>exists b n,directory_read_piece s hp tab parts records zones b n /\contained_word b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
End Qz19c3.

Module Qz19c4.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qz15f7 Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.
Import Qz164a.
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
End Qz19c4.

Module Qz19c5.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qz15f7 Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.
Import Qz164a Qz1648 Qz679 Qz19c4 Qzefd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_miss_physical {F} X(s0 s u:state 64 F) rows rec0 r heap R out key base len:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qz9fd.table_stride r)key 32 ->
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
End Qz19c5.

Module Qz19c6.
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
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c Qz159.
Import Qz1465 Qz15ec Qz19c0 Qz164a.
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
End Qz19c6.

Module Qz19c7.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qz15f7 Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.
Import Qz164a Qz1648 Qz679 Qz19c5 Qz19c6 Qz1652 Qz1465.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_lookup_physical_word {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret base len a:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qz9fd.table_stride r)key 32 ->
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
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0070.Qz15f5.loc]in Choice.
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
End Qz19c7.

Module Qz19c8.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1653 Qz49 Qz1652 Qz164f Qz15f7 Qz9fd.
Import Qz19c7.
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
cbn[ProofBatch0070.Qz15f5.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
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
End Qz19c8.

Module Qz19c9.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19be Qz19bf Qz19c2 Qz14e8 Qz1431 Qz14e7 Qz1427 Qz39b Qz164f Qz9fd Qz2f5.
Import Qz19c3 Qz19c8.
End Qz19c9.

Module Qz19ca.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz2ff Qz1429 Qz14a6 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz1430.
Import Qz1431 Qz14be Qz14bf Qz14d4 Qz1428 Qz69c.
Import Qz14d5.
Import Qz14e0.
Theorem fill_catalog_private_floor {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ensure_fields s ->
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
End Qz19ca.

Module Qz19cb.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14d5.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qz14b5 Qz1430.
Import Qz1431 Qz14be Qz14d4 Qz14bf Qz14e0.
Import Qz19ca Qz14e1.
Theorem allocate_catalog_private_floor {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ensure_allocate s ->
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
End Qz19cb.

Module Qz19cc.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14be Qz14d4 Qz14bf Qz14e1.
Import Qz14d5.
Import Qz19cb Qz14e2.
Definition private_catalog_creation {F}(s:state 64 F)ptr records zones (rs:word 64->Prop)(zs:list_zones):=
(forall p,rs p ->records p \/p=ptr) /\forall b len,catalog_regions rs zs b len ->
catalog_regions records zones b len \/exists l,gas_cell s ptr 16=Word l /\w2n l<=w2n b.
Theorem ensure_private_catalog_creation {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_bal_ensure_account)s ->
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
End Qz19cc.

Module Qz19cd.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14be Qz14d4 Qz14bf Qz14e1.
Import Qz14e2.
Import Qz14d5.
Import Qz19cc.
Theorem catalog_directory_ensure_private {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_bal_ensure_account)s ->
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
End Qz19cd.

Module Qz19ce.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz9fd Qzdb Qz19cd Qz19cc.
End Qz19ce.

Module Qz19cf.
Import Base Classical.
Import words.
Import panSem.
Import Qz14be Qz14d5 Qz1430 Qz1431 Qz14e7 Qz67b Qzdb.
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
End Qz19cf.

Module Qz19d0.
Import Base Classical.
Import words.
Import panSem.
Import Qz164b Qz14e6 Qz183 Qz186 Qz5c5 Qz67d Qz67b Qz680 Qz162 Qz4b Qz1 Qz681 Qz67a Qz17c Qzdb.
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

Import Qz164e Qz9fd Qz1431 Qz14e7.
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
End Qz19d0.

Module Qz19d1.
Import Base Classical.
Import words.
Import panSem.
Import Qz14be Qz14d5 Qz1430 Qz1431 Qz14e7 Qz67b Qzdb Qz19cc Qz19cf Qz9fd Qz164a Qz19d0 Qz164e Qz15f7 Qze1d Qze55 Qzdeb.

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
End Qz19d1.

Module Qz19d2.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19be Qz19bf Qz19c2 Qz14e8 Qz1431 Qz14e7 Qz1427 Qz39b Qz164f Qz9fd Qz2f5.
Import Qz19c3 Qz19c8.
Import Qz19ce Qz19d1.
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
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz1757.

Import Qz19b6.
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
End Qz19d3.

Module Qz19d4.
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
Import Qz164d Qz164c Qz15f5 Qz141e Qz6af Qz1424 Qz635 Qz1422 Qz1421 Qz39b Qz162 Qz4b Qz1 Qz7e Qz19d Qz6b0 Qz15f7 Qz1a3 Qz50 Qz17 Qz5 Qz3 Qz46 Qzdb.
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
End Qz19d4.

Module Qz19d5.
Import Base Classical.
Import words.
Import panSem.
Import Qz164b Qz14e6 Qz183 Qz186 Qz5c5 Qz67d Qz67b Qz680 Qz162 Qz4b Qz1 Qz681 Qz67a Qz17c Qzdb.
Open Scope N_scope.

Import Qz19d0 Qz164f Qz14be Qz1428 Qz14df.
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
End Qz19d5.

Module Qz19d6.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import Qz164b Qz164f Qz19d5 Qz19d0 Qz67b Qz67d Qz183 Qz15f0 Qz1428 Qz14be Qz66d Qz3 Qz162 Qz1 Qzdb Qz17 Qz4b.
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
End Qz19d6.

Module Qz19d7.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19d4 Qz164e.
Import Qz19d6.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19d4 Qz164e.
Import Qz19d7.
Import Qz19d6.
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
End Qz19d8.

Module Qz19d9.
Import Base Classical.
Import words.
Import panSem.
Import Qz14be Qz14d5 Qz1430 Qz1431 Qz67b Qzdb Qz19cc Qz19d1 Qz9fd Qz164a Qz164e Qz15f7 Qze1d.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz9fd Qzdb Qz19cd Qz19cc.
Import Qz19d8 Qz19d9 Qz19d1.
Theorem storage_add_registered_directory_prefix {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial add_body s ->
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
cbn[ProofBatch0070.Qz15f5.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19d4 Qz164e.
Import Qz1648 Qz679.
Theorem storage_insert_region_origin {F} X(s0 s t:state 64 F) heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->
resident_table_query(table_address r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qz9fd.table_stride r0)key 32 ->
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
set(r1:=Qze20.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,Qze20.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order table_address]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,r1,Qze20.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qz15f7 Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.
Import Qz164a Qz1648 Qz679 Qz19c4 Qzefd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19db.
Theorem storage_miss_region_origin {F} X(s0 s u:state 64 F) rows rec0 r heap R out key:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qz9fd.table_stride r)key 32 ->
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
End Qz19dc.

Module Qz19dd.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19d4 Qz164e.
Import Qz1652 Qz4eb.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qz15f7 Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.
Import Qz164a Qz1648 Qz679 Qz19c4 Qzefd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19dc Qz19dd Qz1652.
Theorem storage_lookup_region_origin {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qz9fd.table_stride r)key 32 ->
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
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0070.Qz15f5.loc]in Choice.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19d4 Qz164e.
Import Qz164f Qz1653 Qz19de Qz1652.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1653 Qz49 Qz1652 Qz164f Qz15f7 Qz9fd.
Import Qz19c7.
Import Qz19de.
Import Qz19df.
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
cbn[ProofBatch0070.Qz15f5.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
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
End Qz19e0.

Module Qz19e1.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz19be Qz19bf Qz19c2 Qz14e8 Qz1431 Qz14e7 Qz1427 Qz39b Qz164f Qz9fd Qz2f5.
Import Qz19c3 Qz19c8.
Import Qz19ce Qz19d1.
Import Qz19da Qz19e0 Qz19d9 Qz15f7.
Theorem storage_add_returns_private_group {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial add_body s ->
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
End Qz19e1.

Module Qz19e2.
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
Import Qz39b Qz142a Qz4c1 Qz19bd.
Import Qz15ce Qz19be Qz19c3 Qz19c2 Qz15f5 Qz164a Qz1656 Qz1653 Qz164f Qz164e Qz1652 Qz15f7 Qz15ec Qz67e Qz66d Qz1757 Qz19b9 Qz1d Qz14d5 Qz175c Qz14f3.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Local Definition add_names:=Eval vm_compute in grow_preparation 18 [strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qz2f5.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member add_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz19c9 Qz14e7 Qz19be Qz14d5 Qz164e.
Import Qz19d2 Qz19d1 Qz19b6.
Import Qz19d3 Qz19e1.
Definition storage_scan_ownership {F} X (s:state 64 F) dir out hp (parts:word 64->N->Prop) records zones :=
exists origin registry regions,xgroup_inv X origin s hp registry regions out /\ accounts_inv s hp dir registry regions X /\private_storage_apart registry regions records zones.
End Qz19e2.

Module Qz19e3.
Import Base Classical.
Import words.
Import panSem.
Import Qz1428 Qz696 Qz68e Qz681 Qz183 Qz186 Qz17c Qzdb Qze1d.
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
End Qz19e3.

Module Qz19e4.
Import Base Classical.
Import words.
Import panSem.
Import Qz1430 Qz1431 Qz10a8 Qzdb Qz4b Qz14be Qz67b Qz19e3.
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
End Qz19e4.

Module Qz19e5.
Import Base Classical.
Import words.
Import panSem.
Import Qz19e4 Qz175c Qz19b6 Qz19e2 Qz14be Qzd6c Qz14ef Qz14e9 Qz14f3 Qz1431 Qz1759 Qz154e Qz14f1 Qz19d1 Qz67b Qz1756 Qz162 Qzdb Qz4b.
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
End Qz19e5.

Module Qz19e6.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz58 Qz384.
Import Qz14c5 Qz14cf Qz13db.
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
End Qz19e6.

Module Qz19e7.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz384.
Import Qz1536 Qz68d Qz689 Qz68b Qz50 Qz14b8.
Import Qz19e6.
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
End Qz19e7.

Module Qz19e8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15f0 Qz164a Qz164e Qz164f Qz15f7 Qz15ec Qz1654 Qz1656 Qz162 Qz680 Qz67d Qz4b Qz67b Qz39b Qz9fd Qz1431 Qz19d1 Qz19e2 Qzdb Qz1.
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
End Qz19e8.

Module Qz19e9.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz384.
Import Qz1536 Qz68d Qz689 Qz68b Qz50 Qz14b8.
Import Qz19e6.
Import Qz19e7 Qz19d5 Qz19e8 Qz19e2 Qz19d1 Qz164f Qz164e.
Import Qz164a Qz15f7 Qz9fd Qz13db Qz39b Qz1537.
Import Qz19e3 Qz164b Qz67d Qz68e.
Theorem catalog_backed_storage_registry {F} X(origin s:state 64 F)hp dir registry R out parts records zones:
xgroup_inv X origin s hp registry R out ->accounts_inv s hp dir registry R X ->
private_storage_apart registry R records zones ->catalog_directory s hp dir parts records zones ->
let kept:=fun rec r=>registry rec r /\records rec in
xgroup_inv X origin s hp kept R out /\ accounts_inv s hp dir kept R X /\private_storage_apart kept R records zones.
Proof.
intros ((Group & Sep & Frozen) & Regions) (Name & Base & Accounts) Private (_ & _ & _ & _ & Index & Lists) kept.
assert(Sub:forall b n,prot_regions kept R X b n ->prot_regions registry R X b n).
{ intros b n [L|[L|(rec & r & (Row & Member) & Layout)]];[now left|right;now left|right;right;exists rec,r;auto]. }
split.
- split;[split|exact Regions].
+ destruct Group as(Each & Pair);split;[intros rec r (Row & _);exact(Each rec r Row)|intros rec r ptr q (Row & _) (Other & _);exact(Pair rec r ptr q Row Other)].
+ split;[|exact Frozen]. intros b n Xb;destruct(Sep b n Xb)as(Floor & Width & End & Ap & Rows).
split;[exact Floor|split;[exact Width|split;[exact End|split;[exact Ap|]]]];intros rec r (Row & _);exact(Rows rec r Row).
- split;[split;[exact Name|split;[exact Base|]]|].
+ destruct(accounts_at_intro s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
destruct AT as[(Ly & H & Empty & Min & K & Nn & O & End & S)|
(pos & next & S & Ready & Nx & Eq & Min & K & Nn & O & End & nodes & last & Ns & Last & Vals)].
* left;do 8(split;[assumption|]);intros b n B;exact(S b n (Sub b n B)).
* right;exists pos,next;split;[intros b n B;exact(S b n(Sub b n B))|].
do 8(split;[assumption|]).
destruct(directory_allocated_records s hp dir parts records Index)as(nodes' & last' & N' & L' & Alloc).
destruct N' as(_ & N'),L' as(_ & L');rewrite(proj2 Ns)in N';injection N' as <-;rewrite(proj2 Last)in L';injection L' as <-.
exists nodes,last;split;[exact Ns|split;[exact Last|]].
intros i v I Tag Value;destruct(Vals i v I Tag Value)as(r & Row);exists r;exact(conj Row(Alloc i v I Tag Value)).
+ intros c k [List|(rec & r & (Row & _) & Seg)];apply(Private c k);[now left|right;exists rec,r;auto].
Qed.
End Qz19e9.

Module Qz19ea.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz384.
Import Qz1536 Qz68d Qz689 Qz68b Qz50 Qz14b8.
Import Qz19e6.
Import Qz19e7 Qz19d5 Qz19e8 Qz19e2 Qz19d1 Qz164f Qz164e.
Import Qz164a Qz15f7 Qz9fd Qz13db Qz39b Qz1537.
Import Qz19e9 Qz14d5 Qz1429 Qz14e7 Qz14e6 Qze1d.
Theorem account_list_update_storage {F} X(s t:state 64 F)hp top dir out parts records zones more rs zs ad kind:
storage_scan_ownership X s dir out hp parts records zones ->catalog_directory s hp dir parts records zones ->
catalog_directory t top dir more rs zs ->directory_growth hp parts records zones more rs zs ->
aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->records ad ->
(forall a,w2n a+8<=w2n hp ->(forall p len,zones ad kind p len ->segment_apart a 8 p len) ->memory t a=memory s a) ->
storage_scan_ownership X t dir out top more rs zs.
Proof.
intros(origin & rows & R & Before & AI & Private) Dir Final (_ & GrowRecords & GrowZones) Al Span Dom Byte Rec Keep.
destruct(catalog_backed_storage_registry X origin s hp dir rows R out parts records zones Before AI Private Dir)as(Group & (Name & Base & Accounts) & Apart).
set(registry:=fun rec r=>rows rec r /\records rec)in *.
destruct(accounts_at_intro s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
assert(Below:forall b n,prot_regions registry R (fun _ _=>False)b n ->w2n b+n<=w2n hp).
{ intros b n [L|[[]|(rec & r & Member & Seg)]];[exact(proj2(proj2(proj1(proj2 Group)b n L)))|].
destruct(proj1(proj1(proj1 Group)) rec r Member)as(_ & _ & (_ & Ready & _) & _ & _ & End).
destruct Seg as[S|(-> & ->)];[exact(proj2(proj2(row_segment_bounds s hp r b n Ready S)))|exact End]. }
assert(NewApart:private_storage_apart registry R rs zs).
{ intros b n S;pose proof(Apart b n S)as(OldR & OldZ).
assert(B:w2n b+n<=w2n hp)by(apply Below;destruct S as[L|(p & r & M & T)];[now left|right;right;exists p,r;auto]).
split;[intros p P;destruct(GrowRecords p P);[apply OldR;assumption|right;lia]|intros p len P;destruct(GrowZones p len P);[apply OldZ;assumption|right;lia]]. }
refine(storage_index_ownership_transfer X X origin s t hp top registry R out dir ks ns ord half more rs zs Group NewApart Name Base AT (proj1 Final) Al Span Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final))) _ _ _ _).
- intros b len a Phys Cell;apply Keep;[specialize(Below b len Phys);unfold contained_word in Cell;lia|].
intros p size Zone;assert(Seg:segment_apart p size b len).
{ destruct Phys as[Region|[[]|(rec & r & Member & [Table|(-> & ->)])]].
- exact(proj2(Apart b len(or_introl Region)) p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- exact(proj2(Apart b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table))))) p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Dir))))) rec ad kind p size (proj2 Member) Rec Zone)as A;unfold segment_apart in *;lia. }
unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len a Seg Cell;apply Keep.
+ destruct(accounts_at_table_piece s hp dir _ _ ks ns ord half b len AT Seg)as(keys & nodes & order & pos & cap & Ly & End & _ & _ & _ & Piece).
pose proof(Qz1429.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold contained_word in Cell;lia.
+ intros p size Zone;pose proof(account_table_apart_catalog_zone s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qz19ea.

Module Qz19eb.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz58 Qz384.
Import Qz14c5 Qz14cf Qz13db.
Import Qz14c1 Qz14dd Qz14af.
Lemma account_list_frame_word {F}(s:state 64 F)hp parts records zones ad k l a:
account_list_catalog s hp parts records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->segment_apart a 8 p len) ->
exists d n cap,builder_list_layout s l d hp n cap (account_list_width k)(word_points_to a(memory s a)).
Proof.
intros Cat Rec Cell Old Away.
destruct(resident_slot_at_update s (zones ad k) ad (account_list_offset k)(account_list_width k) l hp
(catalog_lists _ _ _ _ _ Cat ad Rec k) Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Cat ad k p len Rec Z))
as(d & n & cap & Order & Before & Bound & (p & len & P & PL & PH) & (q & size & Q & QL & QH) & (Words & Used & Cap & Width & Span & Rest)).
exists d,n,cap;do 5(split;[assumption|]);intros x Own;change(x=a)in Own;subst x;split;[exact Old|split].
- destruct(Away q size Q);unfold outside_bytes;[left|right];lia.
- intros off In Eq;assert(Small:off<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia).
change(a=(l+n2w off)%w)in Eq;specialize(Away p len P);rewrite Eq in Away;unfold segment_apart in Away;rewrite frame_slot_offset in Away by(pose proof(w2n_lt d);lia);lia.
Qed.
Theorem account_row_word {F}kind(s t:state 64 F)hp tab parts records zones ad k l idx rv:
catalog_directory s hp tab parts records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros (H & Name & Floor & Bounds & Index & Cat) Rec Slot W M Hi Arg Id V Run a Old Away.
destruct(account_list_frame_word s hp parts records zones ad k l a Cat Rec Slot Old Away)as(d & n & cap & Layout).
rewrite <- W in Layout;exact(concrete_builder_row_frame kind s t l d hp n cap _ idx rv M H Hi Arg Id V Layout Run a eq_refl).
Qed.
Theorem account_nonce_word {F}(s t:state 64 F)hp tab parts records zones ad l idx val rv:
catalog_directory s hp tab parts records zones ->records ad ->gas_cell s ad 24=Word l ->mapped s ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad NonceList p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros(H & Name & Floor & Bounds & Index & Cat) Rec Slot M Hi Local Id V Run a Old Away.
destruct(account_list_frame_word s hp parts records zones ad NonceList l a Cat Rec Slot Old Away)as(d & n & cap & Layout).
exact(nonce_count_frame s t hp l idx val rv d n cap _ M H Hi Local Id V Layout Run a eq_refl).
Qed.
End Qz19eb.

Module Qz19ec.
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
Import Qz15f5 Qz164a Qz164e Qz1 Qz15ec Qz17 Qz2ff Qz4d0 Qz50 Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz66d Qz67b Qz4b Qz162 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1534 Qz14e3 Qz1428 Qz14d5 Qz14be Qz13e7 Qz1d Qzc2c.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0070.Qz15f5.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz9fd Qzdb Qz19cd Qz19cc.
Import Qz19d8 Qz19d9 Qz19d1.
Import Qz19e2.
Import Qz19d6.
Theorem ensure_account_storage_ownership {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial (function_body guestFn_bal_ensure_account) s ->
storage_scan_ownership X s acc out hp segments records zones ->catalog_directory s hp acc segments records zones ->
has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b n,segments b n /\contained_word b n a) ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists top more rs zs,storage_scan_ownership X t acc out top more rs zs /\ catalog_directory t top acc more rs zs /\
rs ptr /\directory_growth hp segments records zones more rs zs /\builder_segments_agree s t segments /\w2n hp<=w2n top.
Proof.
intros M Base Root (origin & rows & R & Inv & AI & Apart) Cat Key Fit QC Run.
destruct(storage_ensure_account_physical_key X origin s t hp rows R out acc key ptr Inv AI (path_mapped _ _ _ _ M Root) Key (catalog_physical_account_query s hp acc segments records zones key Cat QC) Fit Run)as(top & nextrows & Class & Le & Inc & Selected & Ig & Ag).
pose proof(proj2 Inv)as(_ & _ & _ & _ & _ & H & Al & Limit).
destruct(catalog_directory_ensure_private initial s t hp acc segments records zones key ptr M Base Root Cat Al Limit Key QC Fit Run)
as(stop & more & rs & zs & AS & Span & Rec & Ext & Agree & Growth & Private & Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_ & _ & _ & _ & _ & Ph & _);unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
exists stop,more,rs,zs;split;[exists origin,nextrows,R|];repeat (split;[assumption|]).
exact(private_storage_after_ensure X origin s t hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart).
exact Le.
Qed.
End Qz19ec.

Module Qz19ed.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14be Qz14d4 Qz14bf Qz14e1.
Import Qz14e2.
Import Qz1534 Qz14e3 Qzc2c Qz195 Qz159.
Import Qz14d5.
Lemma bound_account_scalar {F}(s t mid:state 64 F) q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qz19ec Qz19e2 Qz164a Qz15f7 Qz164e Qz9fd.
Lemma storage_ownership_same_frame {F} X(s t:state 64 F)hp tab out parts records zones:
state_frame t=state_frame s ->storage_scan_ownership X s tab out hp parts records zones ->
storage_scan_ownership X t tab out hp parts records zones.
Proof.
intros Frame(origin & rows & R & Group & Accounts & Private);exists origin,rows,R.
split;[exact(xinv_frame X origin s t hp rows R out Frame Group)|split;[|exact Private]].
change(accounts_inv(state_frame t)hp tab rows R X);rewrite Frame;exact Accounts.
Qed.
Theorem storage_after_account_binding {F}(start s t:state 64 F) q hp tab segments records zones key rv X out:
let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached Qz1d.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word caller(strlit "ad")ptr /\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\directory_growth hp segments records zones more rs zs /\catalog_directory caller stop tab more rs zs /\storage_scan_ownership X caller tab out stop more rs zs.
Proof.
intros root M Base Enter Storage Dir Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs & b & ls & rt & val & mid & last & Args & Look & At & Call & Post & Tail & Exit & Tick).
destruct(bound_account_scalar s t mid q (strlit "ad") vs b ls rt val rv Args Look Call Run)as(ptr & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:catalog_directory entry hp tab segments records zones)by(exact(catalog_directory_same_frame s entry hp tab segments records zones eq_refl Dir)).
destruct(ensure_account_storage_ownership X start entry mid hp out tab key ptr segments records zones M Base At
(storage_ownership_same_frame X s entry hp tab out segments records zones eq_refl Storage) D eq_refl Fit Query Call)
as(stop & more & rs & zs & NextStorage & After & Member & Progress & Agree & Le).
pose proof NextStorage as(org & rr & regions & G & _).
pose proof(proj2 G)as(_ & _ & _ & _ & _ & H & Align & Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply bind_same|split]]]].
- intros x N;unfold caller;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj (conj Le Hi)(conj Member(conj Progress(conj(catalog_directory_same_frame mid caller stop tab more rs zs eq_refl After)(storage_ownership_same_frame X mid caller stop tab out more rs zs eq_refl NextStorage)))))).
Qed.
End Qz19ed.

Module Qz19ee.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz72 Qz356 Qz40a Qz357.
Import Qz657 Qz14af Qz142f.
Definition account_vector_heap_helpers:=map strlit ["memcpy";"lst_push";"lst_upsert_idx"].
Definition account_vector_heap_calls:=fold_left add_arena_routine account_vector_heap_helpers allocator_only.
Lemma account_row_alignment {F}kind:@credit_effect aligned_heap_global F(row_update kind).
Proof.
refine(credit_check_sound _ unrelated_heap_alignment account_vector_heap_calls _ _ _).
- exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) account_vector_heap_helpers allocator_only allocator_aligned_heap).
- destruct kind;vm_compute;reflexivity.
Qed.
Lemma account_nonce_alignment {F}:@credit_effect aligned_heap_global F nonce_count_entry.
Proof.
refine(credit_check_sound _ unrelated_heap_alignment account_vector_heap_calls _ _ _).
- exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) account_vector_heap_helpers allocator_only allocator_aligned_heap).
- vm_compute;reflexivity.
Qed.
End Qz19ee.

Module Qz19ef.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz1535 Qz2ff Qz66d Qz195 Qz384 Qz29f Qzc2c.
Definition account_row_pair kind k:=(kind=BalanceRow /\k=BalanceList) \/(kind=CodeRow /\k=CodeList).
Import Qz14d5.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:
account_row_pair kind k ->has_word s(strlit "ad")ptr ->evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists l,eval s(row_list kind)=Some(ValWord l) /\gas_cell s ptr(account_list_offset k)=Word l.
Proof.
intros Pair Ad Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & mid & last & Args & Rest).
change(extra.OPT_MMAP(eval s)[row_list kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(row_list kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(scalar_load_word _ _ _ E)as(l & ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(local_field_pointer s _ _ l E)as(p & P & Cell);unfold has_word in P;rewrite Ad in P;injection P as <-;exact Cell.
Qed.
Import Qz19ea Qz19eb Qz19ed Qz19ee Qz19e2 Qz164a Qz657.
Theorem storage_account_row_function {F}kind k(start s t:state 64 F) hp tab segments records zones key idx rv X out:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body(row_function kind))s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->row_values kind s ->evaluate(function_body(row_function kind),s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs /\storage_scan_ownership X t tab out stop more rs zs.
Proof.
intros Pair M Base At Storage Dir Key Query Fit I V Run.
assert(Body:function_body(row_function kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](row_update kind))by(destruct Pair as[(-> & _)|(-> & _)];reflexivity).
rewrite Body in At,Run.
destruct(storage_after_account_binding start s t (row_update kind) hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next & SLayout).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l & Arg & Cell).
assert(Id:has_word caller(strlit "idx")idx)by(unfold has_word;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> & _)|(-> & _)].
- destruct V as(w & Val & Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c & len & C & L);exists c,len;unfold has_word;rewrite !Locals by discriminate;auto. }
destruct(catalog_directory_row kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow) Arg Id Values Tail)as(stop & more & fresh & Room & Second & End).
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(account_row_alignment kind caller last _ Ms (ex_intro _ mid(conj(proj1 Next)Align)) Tail Logic.I)as(h & PH & AH).
assert(P:heap_ptr_at last stop)by exact(proj1 End);unfold heap_ptr_at in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof(account_list_update_storage X caller last mid stop tab out seg rs zs more rs fresh ptr k SLayout Next End Second AH Room Dom Byte Member
(account_row_word kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity) Ms (proj2 Grow) Arg Id Values Tail))as After.
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(catalog_directory_same_frame last t stop tab more rs fresh Exit End)|exact(storage_ownership_same_frame X last t stop tab out more rs fresh Exit After)].
Qed.
End Qz19ef.

Module Qz19f0.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz1535 Qz2ff Qz66d Qz195 Qz384 Qz29f Qzc2c.
Import Qz159 Qz142f Qz191.
Import Qz14d5.
Import Qz19ea Qz19eb Qz19ed Qz19ee Qz19e2 Qz164a Qz657.
Theorem storage_nonce_function {F}(start s t:state 64 F) hp tab segments records zones key idx val rv X out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_add_nonce_change)s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->evaluate(function_body guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs /\storage_scan_ownership X t tab out stop more rs zs.
Proof.
intros M Base At Storage Dir Key Query Fit I V Run.
destruct(storage_after_account_binding start s t _ hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next & SLayout).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & Read & Rest & ->);destruct(scalar_load_word _ _ _ Read)as(l & ->).
destruct(local_field_pointer caller _ _ l Read)as(p & P & Cell);unfold has_word in P;rewrite Ad in P;injection P as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in * end.
assert(Same:state_frame scan=state_frame caller)by reflexivity.
assert(D:catalog_directory scan mid tab seg rs zs)by(exact(catalog_directory_same_frame caller scan mid tab seg rs zs Same Next)).
assert(Id:has_word scan(strlit "idx")idx /\has_word scan(strlit "new_nonce")val).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(catalog_directory_nonce scan u mid tab seg rs zs ptr l idx val rv D Member Cell (path_mapped _ _ _ _ M Here)(proj2 Grow)(bind_same _ _ _)(proj1 Id)(proj2 Id)Rest)
as(stop & more & fresh & Room & Second & End).
pose proof(storage_ownership_same_frame X caller scan mid tab out seg rs zs Same SLayout)as Ss.
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(account_nonce_alignment scan u _ Ms (ex_intro _ mid(conj(proj1 D)Align)) Rest Logic.I)as(h & PH & AH).
assert(P:heap_ptr_at u stop)by exact(proj1 End);unfold heap_ptr_at in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
pose proof(account_list_update_storage X scan u mid stop tab out seg rs zs more rs fresh ptr NonceList Ss D End Second AH Room Dom Byte Member
(account_nonce_word scan u mid tab seg rs zs ptr l idx val rv D Member Cell Ms (proj2 Grow)(bind_same _ _ _)(proj1 Id)(proj2 Id)Rest))as After.
assert(Frame:state_frame t=state_frame u)by(rewrite Exit;reflexivity).
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(catalog_directory_same_frame u t stop tab more rs fresh Frame End)|exact(storage_ownership_same_frame X u t stop tab out more rs fresh Frame After)].
Qed.
End Qz19f0.

Module Qz19f1.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz384.
Import Qz1536 Qz68d Qz689 Qz68b Qz50 Qz14b8.
Import Qz19e6.
Import Qz19e7 Qz19d5 Qz19e8 Qz19e2 Qz19d1 Qz164f Qz164e.
Import Qz164a Qz15f7 Qz9fd Qz13db Qz39b Qz1537.
Theorem account_remove_storage_ownership {F} X(origin s t:state 64 F)hp dir registry R out parts records zones k key idx rv:
xgroup_inv X origin s hp registry R out ->accounts_inv s hp dir registry R X ->
private_storage_apart registry R records zones ->(forall rec r,registry rec r ->records rec) ->
mapped s ->catalog_directory s hp dir parts records zones ->has_word s(strlit "addr")key ->
has_word s(strlit "which")(n2w(account_list_offset k)) ->has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
catalog_directory t hp dir parts records zones /\storage_scan_ownership X t dir out hp parts records zones.
Proof.
intros Group (Name & Base & Accounts) Private Back M Dir Key Off Width Id Run.
pose proof(catalog_remove_function s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run)as Final.
split;[exact Final|].
destruct(accounts_at_intro s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & H & Al & Lim).
refine(storage_index_ownership_transfer X X origin s t hp hp registry R out dir ks ns ord half parts records zones Group Private Name Base AT (proj1 Final) Al ltac:(lia) Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final))) _ _ (proj1(proj2(proj1 Group))) _).
- intros b len a Phys Cell;apply(account_remove_change_word s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
assert(Seg:segment_apart p size b len).
{ destruct Phys as[Region|[[]|(rec & r & Member & [Table|(-> & ->)])]].
- exact(proj2(Private b len(or_introl Region)) p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- exact(proj2(Private b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table))))) p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Dir))))) rec ad k p size (Back rec r Member) Rec Zone)as A.
unfold segment_apart in *;lia. }
unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len a Seg Cell;apply(account_remove_change_word s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
pose proof(account_table_apart_catalog_zone s hp dir _ _ ks ns ord half parts records zones b len ad k p size AT Seg Dir Rec Zone)as Away.
unfold contained_word in Cell;unfold segment_apart in *;lia.
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qz19f1.

Module Qz19f2.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz384.
Import Qz1536 Qz68d Qz689 Qz68b Qz50 Qz14b8.
Import Qz19e6.
Import Qz19e7 Qz19d5 Qz19e8 Qz19e2 Qz19d1 Qz164f Qz164e.
Import Qz164a Qz15f7 Qz9fd Qz13db Qz39b Qz1537.
Import Qz19f1 Qz19e9.
Theorem account_remove_preserves_storage {F} X(s t:state 64 F)hp dir out parts records zones k key idx rv:
storage_scan_ownership X s dir out hp parts records zones ->mapped s ->catalog_directory s hp dir parts records zones ->
has_word s(strlit "addr")key ->has_word s(strlit "which")(n2w(account_list_offset k)) ->
has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
catalog_directory t hp dir parts records zones /\storage_scan_ownership X t dir out hp parts records zones.
Proof.
intros(origin & rows & R & Group & Accounts & Private) M Dir K O W I Run.
destruct(catalog_backed_storage_registry X origin s hp dir rows R out parts records zones Group Accounts Private Dir)as(G & A & P).
exact(account_remove_storage_ownership X origin s t hp dir (fun rec r=>rows rec r /\records rec) R out parts records zones k key idx rv G A P (fun rec r E=>proj2 E) M Dir K O W I Run).
Qed.
End Qz19f2.

Module Qz19f3.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz1535 Qz2ff Qz66d Qz195 Qz384 Qz29f Qzc2c.
Import Qz1537 Qz1538 Qz1539 Qz14d5 Qz153b Qz19d Qz5f5 Qz1490 Qz152d.
Import Qz19ef Qz19f0 Qz19f2 Qz19e2 Qz164a.
Theorem storage_vector_function {F}(start before s t:state 64 F) cmd hp tab segments records zones rv X out:
List.In cmd vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call before ->
reached system_incorporate_call before cmd s ->storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
(forall key,has_word s(strlit "addr")key ->(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64) ->
evaluate(cmd,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs /\storage_scan_ownership X t tab out stop more rs zs.
Proof.
intros Choices M Base Start At Storage Dir Query Run.
pose proof(path_code _ _ (proj1 M) _ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(storage_account_row_function BalanceRow BalanceList start s t hp tab segments records zones key idx rv X out (or_introl(conj eq_refl eq_refl)) M Base Enter Storage Dir K Q Fit I V Run).
- destruct(vector_nonce_parameters before s C At)as(key & idx & v & K & I & V);destruct(Query key K)as(Q & Fit).
exact(storage_nonce_function start s t hp tab segments records zones key idx v rv X out M Base Enter Storage Dir K Q Fit I V Run).
- destruct(vector_code_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(storage_account_row_function CodeRow CodeList start s t hp tab segments records zones key idx rv X out (or_intror(conj eq_refl eq_refl)) M Base Enter Storage Dir K Q Fit I V Run).
- destruct(vector_remove_parameters before s C At)as(key & idx & K & I).
destruct(account_change_field before s C At)as(off & width & Shape & O & W).
pose proof Storage as(org & rr & reg & Group & _);pose proof(proj2 Group)as(_ & _ & _ & _ & _ & H & Al & High).
exists hp,segments,records,zones;split;[lia|split;[apply directory_growth_refl|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(account_remove_preserves_storage X s t hp tab out segments records zones BalanceList key idx rv)|apply(account_remove_preserves_storage X s t hp tab out segments records zones NonceList key idx rv)|apply(account_remove_preserves_storage X s t hp tab out segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qz19f3.

Module Qz19f4.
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
Import Qz174c Qz1554 Qz889 Qzc30 Qz183 Qz154e Qzd62 Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1531 Qz146a Qz13e7 Qz1752 Qz2f5 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz19b6 Qz19e2 Qz19e5 Qz19f3.
Import Qz6b0 Qzd66 Qzdea Qzf0b Qz1755.
Theorem account_vector_retains_transaction_row {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
forall spec,List.In spec tx_rows ->forall h r,heap_ptr_at u h ->reusable_instance_ready u h r ->gas_cell u tx(record_offset spec)=Word(table_address r) ->
forall top q,heap_ptr_at z top ->reusable_instance_ready z top q ->gas_cell z tx(record_offset spec)=Word(table_address q) ->q=r.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
intros spec Member h r Ph R Slot top q Pt Q SlotT.
destruct(row_binding_member u tx _ _ spec T Member)as(xs & row & ys & Eq & Bind & W & Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ident:r=row)by(apply(reusable_address_unique u h hp r row R(proj1(proj1 G row InR)));pose proof(proj2 Bind)as Fd;change(gas_cell u tx(record_offset spec)=Word(table_address row))in Fd;congruence).
subst row.
pose proof Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit0 & Rest).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build (reached_trans _ _ _ _ _ _ Scan At) Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key))as(stop & more & rs & zs & Grow & Step & End & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(runtime_group_data_frame u z hp stop _ _ G (proj1 Grow) Dom Byte (fun item base size a I S=>Keep base size a(Sep item I base size S)))as Final.
apply(reusable_address_unique z top stop q r Q(proj1(proj1 Final r InR))).
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in Member;repeat destruct Member as[<-|Member];cbn;try lia;contradiction).
assert(Fd:gas_cell z tx(record_offset spec)=gas_cell u tx(record_offset spec)).
{ unfold gas_cell;apply(Keep tx 72);[exact(proj1(proj2 Regions))|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
congruence.
Qed.
End Qz19f4.

Module Qz19f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Theorem code_set_scan_field_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
(exists holder tab key,field_table_entry s transaction_code holder tab key) ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros base owns Entry M Tables Run.
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct Entry as(holder & tab & key & Owner & _ & Field & T & K & V).
change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord holder))in Owner;rewrite Ts in Owner;injection Owner as <-.
set(spec:=Build_record_table 40 52 56 8).
assert(InSpec:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Fresh InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
change(gas_cell s tx 40=Word tab)in Field;change(gas_cell s tx 40=Word(table_address q))in Slot;rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(reusable_set_segment s t hp q key (n2w 1) rv Ready H Max M T K V Run b len a L W Hi(proj1(apart_as_segments _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold gas_cell;apply(Keep tx 72);[left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(gas_cell s tx 16=Word(table_address r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
pose proof(runtime_transaction_rows_apart s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp spec peer q r R H InSpec InP ltac:(discriminate) Slot Ready Other Good)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:instance_segments r (table_address r)88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold gas_cell;eapply(reusable_set_segment s t hp q key (n2w 1) rv Ready H Max M T K V Run (table_address r)88 _ Low Len Hi (proj1(apart_as_segments _ _)Apart _ _ Seg)).
unfold contained_word;assert(off+8<=88)by(cbn in InOff;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz19f5.

Module Qz19f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Theorem code_lookup_registered_scan_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros base owns key M Sk (Before & After) Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->
registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(registered_scan_scratch_frame u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B);intros a _;now rewrite Mem. }
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte).
- pose proof(registered_scan_scratch_frame s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write)as Iu.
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
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte).
Qed.
End Qz19f6.

Module Qz19f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Import Qzefd Qzd78 Qz657 Qz67d Qz13de Qz1513.
Import SourceSemantics Parameters.
Import Qz183 Qz4b Qz17c Qz2f5 Qz1427.
Theorem code_lookup_physical_frame {F}(s t:state 64 F)hp tx key r rv:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 40(table_address r) ->reusable_instance_ready s hp r ->
(forall b n,instance_segments r b n ->segment_apart key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
forall b n a,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n key 52 ->
(forall c k,instance_segments r c k ->segment_apart b n c k) ->contained_word b n a ->memory t a=memory s a.
Proof.
intros M H Al Hi Sk Gap Fit Ts (Domain & Slot) Ready Sep Run.
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- pose proof(f_equal snd Same:globals t=globals s)as Gl;split;[exists hp;split;[unfold heap_ptr_at;now rewrite Gl|auto with *]|split;[now rewrite Gl|]];intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:leaf_table_slot u tx 40(table_address r)).
{ split;[now rewrite D|]. unfold gas_cell;rewrite Write;[exact Slot|right;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(returning_mark_read u mid 40 "k" tx (table_address r) key (proj1 Mu) ltac:(now rewrite G) SlotU K Mark)
as(en & fin & ret & Tab & Key & Val & Entry & Ev & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(P:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite G).
pose proof(f_equal (@memory 64 F) Entry:memory en=memory u)as A.
pose proof(f_equal (@memory 64 F) Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Row:reusable_instance_ready en hp r).
{ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(reusable_contents_frame s en hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) W eq_refl).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal (@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold contained_word in Cell;unfold segment_apart in Sep;lia. }
pose proof(f_equal snd Final:globals t=globals mid)as GT.
pose proof(f_equal (@globals 64 F) Exit:globals mid=globals fin)as GM.
pose proof(f_equal (@globals 64 F) Entry:globals en=globals u)as GE.
destruct(setter_keeps_frontier (w2n hp) en fin _ Me (ex_intro _ hp(conj P(conj(N.le_refl _)Hi))) Ev Logic.I)as(top & Pt & Span).
destruct(setter_keeps_heap_alignment en fin _ Me (ex_intro _ hp(conj P Al)) Ev Logic.I)as(h & Ph & Ah).
rewrite Pt in Ph;injection Ph as <-.
split;[exists top;split;[unfold heap_ptr_at;now rewrite GT,GM|auto]|split].
+ rewrite GT,GM;transitivity(FLOOKUP(globals en)(strlit "bal_accounts"));[exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,en)(proj1 Me) ltac:(vm_compute;reflexivity) _ _ Ev)|now rewrite GE,G].
+ intros b n a Low Width End Away Apart Cell;rewrite E,Z.
transitivity(memory en a);[|rewrite A;apply Write;unfold contained_word in Cell;unfold segment_apart in Away;lia].
apply(reusable_set_segment en fin hp r key (n2w 1) ret Row P Hi Me Tab Key Val Ev b n a Low Width End);[|exact Cell].
apply(proj1(apart_as_segments(fun c k=>c=b /\k=n)r));[intros c k x len [-> ->] In;exact(Apart x len In)|auto].
Qed.
End Qz19f7.

Module Qz19f8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15f0 Qz164a Qz164e Qz164f Qz15f7 Qz15ec Qz1654 Qz1656 Qz162 Qz680 Qz67d Qz4b Qz67b Qz39b Qz9fd Qz1431 Qz19d1 Qz19e2 Qzdb Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19e8 Qz1669 Qz14e7 Qz14e8 Qz14be Qzd6c Qz17 Qz19e5 Qz175c Qz19b6.
Definition storage_index_private_reads {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=
index_owns rows R(fun _ _=>False)dir ks ns ord half b len \/directory_read_piece s hp dir parts records zones b len.
End Qz19f8.

Module Qz19f9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15f0 Qz164a Qz164e Qz164f Qz15f7 Qz15ec Qz1654 Qz1656 Qz162 Qz680 Qz67d Qz4b Qz67b Qz39b Qz9fd Qz1431 Qz19d1 Qz19e2 Qzdb Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19e8 Qz1669 Qz14e7 Qz14e8 Qz14be Qzd6c Qz17 Qz19e5 Qz175c Qz19b6.
Import Qz19f8 Qz19d5 Qze1d.
Lemma storage_private_reads_bounds {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out:
xgroup_inv X origin s hp rows R out ->accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
catalog_directory s hp dir parts records zones ->
forall b len,storage_index_private_reads s hp dir rows R ks ns ord half parts records zones b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros Group AT Dir b len [[Region|Table]|Piece];[| |exact(directory_piece_bounds s hp dir parts records zones Dir b len Piece)].
- destruct Region as[L|[[]|(rec & r & Member & Seg)]];[exact(proj1(proj2 Group)b len L)|].
destruct(proj1(proj1(proj1 Group)) rec r Member)as(_ & _ & (_ & Ready & _) & _ & Low & End).
destruct Seg as[S|(-> & ->)];[exact(row_segment_bounds s hp r b len Ready S)|lia].
- destruct(accounts_at_table_piece s hp dir _ _ ks ns ord half b len AT Table)as(ks' & ns' & ord' & pos & cap & Ly & End & Min & _ & _ & Seg).
pose proof(Qz1429.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
destruct Dir as(_ & _ & Floor & _);destruct Ly as((Tn & No & _) & Tk & Kn & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem register_storage_after_physical_frame {F} X(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=storage_index_private_reads s hp dir rows R ks ns ord half parts records zones in
xgroup_inv X origin s hp rows R out ->private_storage_apart rows R records zones ->
catalog_directory s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
(exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->owns_kept keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_with t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X t dir out).
Proof.
intros keep Inv Private Dir Base M AT (top & H & Al & Span) Keep Dom Byte Name Tables.
assert(Done:catalog_directory t top dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte H (proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(register_independent_storage_layout t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns X out top parts records zones Tables Done).
refine(storage_index_ownership_transfer X X origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private (proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(proj1(proj2(proj1 Inv))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qz19f9.

Module Qz19fa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15f0 Qz164a Qz164e Qz164f Qz15f7 Qz15ec Qz1654 Qz1656 Qz162 Qz680 Qz67d Qz4b Qz67b Qz39b Qz9fd Qz1431 Qz19d1 Qz19e2 Qzdb Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19e8 Qz1669 Qz14e7 Qz14e8 Qz14be Qzd6c Qz17 Qz19e5 Qz175c Qz19b6.
Import Qz19f8 Qz19d5 Qze1d.
Import Qz14f3 Qz19d0.
Lemma storage_private_reads_apart {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out p size:
xgroup_inv X origin s hp rows R out ->accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
catalog_directory s hp dir parts records zones ->X p size ->catalog_protected_region parts records zones p size ->
forall b len,storage_index_private_reads s hp dir rows R ks ns ord half parts records zones b len ->segment_apart b len p size.
Proof.
intros Group AT Dir Xp (Cover & Rec & Zones) b len [[Region|Table]|Piece].
- destruct(proj1(proj2(proj1 Group))p size Xp)as(_ & _ & _ & Lists & Rows).
destruct Region as[L|[[]|(ad & r & Member & Seg)]].
+ destruct(Lists b len L);unfold segment_apart;auto.
+ destruct(Rows ad r Member)as(S & A);destruct Seg as[T|(-> & ->)];[specialize(S b len T)|];unfold segment_apart in *;tauto.
- exact(account_table_piece_apart s hp dir _ _ _ b len p size (accounts_at_elim _ _ _ _ _ ks ns ord half AT)
(accounts_at_table_piece s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Xp))).
- exact(catalog_pieces_apart s hp dir parts records zones p size (proj2(proj2(proj2(proj2(proj2 Dir))))) Cover Rec Zones b len Piece).
Qed.
End Qz19fa.

Module Qz19fb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15f0 Qz164a Qz164e Qz164f Qz15f7 Qz15ec Qz1654 Qz1656 Qz162 Qz680 Qz67d Qz4b Qz67b Qz39b Qz9fd Qz1431 Qz19d1 Qz19e2 Qzdb Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19e8 Qz1669 Qz14e7 Qz14e8 Qz14be Qzd6c Qz17 Qz19e5 Qz175c Qz19b6.
Import Qz19f8 Qz19d5 Qze1d.
Import Qz19f9.
Definition storage_region_extension (hp top:word 64)(X Y:word 64->N->Prop):=
forall b len,Y b len ->X b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n top).
Theorem register_storage_after_physical_growth {F} X (Y:word 64->N->Prop)(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=storage_index_private_reads s hp dir rows R ks ns ord half parts records zones in
xgroup_inv X origin s hp rows R out ->private_storage_apart rows R records zones ->
catalog_directory s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
(exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->owns_kept keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall top,heap_ptr_at t top ->storage_region_extension hp top X Y) ->
registered_scan_with t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership Y t dir out).
Proof.
intros keep Inv Private Dir Base M AT (top & H & Al & Span) Keep Dom Byte Name Tables Ext.
assert(Growth:forall b len,Y b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n top /\(X b len \/w2n hp<=w2n b)).
{ intros b len S;destruct(Ext top H b len S)as[Old|(Fresh & L & W & E)];[|exact(conj L(conj W(conj E(or_intror Fresh))))].
destruct(proj1(proj2(proj1 Inv)) b len Old)as(L & W & E & _);split;[exact L|split;[exact W|split;[lia|now left]]]. }
assert(Done:catalog_directory t top dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte H (proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(register_independent_storage_layout t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y out top parts records zones Tables Done).
refine(storage_index_ownership_transfer X Y origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private (proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(Growth b len P)as(L & W & End & Case);split;[exact L|split;[exact W|split;[exact End|]]];destruct Case as[Old|Fresh];cycle 1.
+ split.
* intros c k Slice;pose proof(storage_private_reads_bounds X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k (or_introl(or_introl(or_introl Slice))));unfold segment_apart;lia.
* intros rec r Row;split.
-- intros c k Seg;assert(V:prot_regions rows R(fun _ _=>False)c k)by(right;right;exists rec,r;auto).
pose proof(storage_private_reads_bounds X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k (or_introl(or_introl V)));unfold segment_apart;lia.
-- assert(V:prot_regions rows R(fun _ _=>False)rec 24)by(right;right;exists rec,r;auto).
pose proof(storage_private_reads_bounds X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir rec 24 (or_introl(or_introl V)));unfold segment_apart;lia.
+ exact(proj2(proj2(proj2(proj1(proj2(proj1 Inv))b len Old)))).
- apply separated_from_parts;intros b len [Slice|[Yb|Row]] c k Seg;pose proof(accounts_at_segments s hp dir _ _ ks ns ord half Base AT c k Seg)as(L & W & E & Sep).
+ exact(Sep b len(or_introl Slice)).
+ destruct(Growth b len Yb)as(_ & _ & _ & [Old|New]);[exact(Sep b len(or_intror(or_introl Old)))|unfold segment_apart;lia].
+ exact(Sep b len(or_intror(or_intror Row))).
Qed.
End Qz19fb.

Module Qz19fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Import Qzefd Qzd78 Qz657 Qz67d Qz13de Qz1513.
Import SourceSemantics Parameters.
Import Qz183 Qz4b Qz17c Qz2f5 Qz1427.
Import Qz1983 Qzefa Qz1444 Qz14ec Qz9f7.
Theorem code_lookup_row_array_origin {F}(s t:state 64 F)hp top tx key r q rv owns:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 40(table_address r) ->
instance_ready s hp r ->instance_ready t top q ->table_address q=table_address r ->
apart_from owns r ->(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall a,query_words key(table_bytes r)a ->exists b n,owns b n /\contained_word b n a) ->
w2n key+table_bytes r<=dimword 64 ->(forall b n,instance_segments r b n ->segment_apart key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros M H Al Hi Sk Gap Fit Ts (Domain & Slot) Ready FinalReady Same Away Bounds Query KeyFit Sep Run.
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- left;apply(reusable_address_unique s top hp q r);[|exact(fresh_instance_is_reusable _ _ _ Ready)|exact Same].
apply fresh_instance_is_reusable;exact(preserved_insert_row t s(eq_sym(f_equal fst Data))(eq_sym Dom)(eq_sym Byte) top q FinalReady).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:leaf_table_slot u tx 40(table_address r)).
{ split;[now rewrite D|]. unfold gas_cell;rewrite Write;[exact Slot|right;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(returning_mark_read u mid 40 "k" tx (table_address r) key (proj1 Mu) ltac:(now rewrite G) SlotU K Mark)
as(en & fin & ret & Tab & Key & Val & Entry & Ev & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(P:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite G).
pose proof(f_equal (@memory 64 F) Entry:memory en=memory u)as A.
assert(R:instance_ready en hp r).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s en hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal (@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold contained_word in Cell;unfold segment_apart in Sep;lia. }
assert(Q:instance_ready fin top q).
{ change(instance_ready(state_frame fin)top q);rewrite <-Exit;change(instance_ready mid top q).
exact(preserved_insert_row t mid(eq_sym(f_equal fst Final))(eq_sym Dom)(eq_sym Byte) top q FinalReady). }
exact(setter_array_origin en fin hp top r q owns key (n2w 1) ret R Q Same Away Bounds Query KeyFit P Al Hi Me Tab Key Val Ev).
Qed.
End Qz19fc.

Module Qz19fd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Import Qzefd Qzd78 Qz657 Qz67d Qz13de Qz1513.
Import SourceSemantics Parameters.
Import Qz183 Qz4b Qz17c Qz2f5 Qz1427.
Import Qz19f6 Qz19f7 Qz19f9 Qz19fa Qz19f8 Qz19b6 Qz19e2 Qz164f Qz164e Qz164a Qz14f3.
Import Qz19fb.
Theorem code_lookup_storage_extension {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X Y:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,heap_ptr_at s hp ->heap_ptr_at t top ->storage_region_extension hp top X Y) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership Y t dir out).
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Run Ext.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Plain.
pose proof(code_lookup_registered_scan_tables s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Sk Order Early Plain Run)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qzdf9.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx key q rv M H A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Accounts as(_ & Base & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
refine(register_storage_after_physical_growth X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Base M AT Top _ Dom Byte KeptName Next (fun top T=>Ext hp top H T)).
intros p len a Phys Cell;destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir (Cover hp q H Row (proj2 Slot) c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qz19fd.

Module Qz19fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Import Qzefd Qzd78 Qz657 Qz67d Qz13de Qz1513.
Import SourceSemantics Parameters.
Import Qz183 Qz4b Qz17c Qz2f5 Qz1427.
Import Qz19f6 Qz19f7 Qz19f9 Qz19fa Qz19f8 Qz19b6 Qz19e2 Qz164f Qz164e Qz164a Qz14f3.
Import Qz19fb.
Import Qz186 Qz19fc Qzefa Qz1514 Qz9f7 Qz1444 Qz19fd.
Definition read_mark_regions {F}(s t:state 64 F)(X:word 64->N->Prop)b len:=
X b len \/(88<=w2n b /\24<=len /\(forall hp,heap_ptr_at s hp ->w2n hp<=w2n b) /\forall top,heap_ptr_at t top ->w2n b+len<=w2n top).
Lemma read_mark_regions_extend {F}(s t:state 64 F)hp top X:
heap_ptr_at s hp ->heap_ptr_at t top ->storage_region_extension hp top X(read_mark_regions s t X).
Proof. intros H T b len [Old|(L & W & From & End)];[now left|right;exact(conj(From hp H)(conj L(conj W(End top T))))]. Qed.

Lemma read_mark_relocated_segments {F}(s t:state 64 F)hp top X r q:
heap_ptr_at s hp ->heap_ptr_at t top ->instance_ready t top q ->table_address q=table_address r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->(forall b len,instance_segments r b len ->X b len) ->
forall b len,instance_segments q b len ->read_mark_regions s t X b len.
Proof.
intros H T (Base & W & Wide & Live) Addr [->|Low] Cover b len Seg;[left;now apply Cover|].
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
destruct Live as(Min' & Ak & An & Ao & E & Shape).
assert(L:exists pos,insertion_table_layout t(table_address q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
assert(Header:b=table_address q /\len=88 \/w2n hp<=w2n b).
{ destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[left;apply Cover;left;auto|right].
split;[exact Lb|split;[exact Min|split]];intros p P;unfold heap_ptr_at in H,T,P;[rewrite H in P|rewrite T in P];injection P as <-;assumption.
Qed.

Theorem code_lookup_retains_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in let Y:=read_mark_regions s t X in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership Y t dir out) /\
forall top q,heap_ptr_at t top ->reusable_instance_ready t top q ->gas_cell t tx 40=Word(table_address q) ->forall b len,instance_segments q b len ->Y b len.
Proof.
intros owns key Y M Sk Order Early Xkey Cover Initial Run.
pose proof(code_lookup_storage_extension s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y out M Sk Order Early Xkey Cover Initial Run (fun hp top=>read_mark_regions_extend s t hp top X))as Next.
split;[exact Next|].
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Rest).
destruct Next as(RuntimeT & h & ps & rs & zs & os & fs & index & PH & Dt & Bt & Tt & Gt & StrongT & RestT).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & r & ys & Eq & Slot & W & Str).
destruct(row_binding_member t tx _ _ spec Tt Member)as(xst & final & yst & Eqt & SlotT & Wt & Strt).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(InT:List.In final(os++fs))by(apply in_or_app;right;rewrite Eqt;apply in_elt).
assert(R:instance_ready s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(Rt:instance_ready t h final)by(apply StrongT;[exact InT|right;exists 40;split;[cbn;tauto|exact(proj2 SlotT)]]).
destruct Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Row:=fresh_instance_is_reusable s hp r R).
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,instance_segments r p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qzdf9.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
destruct(code_lookup_physical_frame s t hp tx key r rv M H A Max Sk ltac:(lia) Fit Ts Slot Row Safe Run)as(_ & _ & Keep).
assert(WordFrame:gas_cell t tx 40=gas_cell s tx 40).
{ unfold gas_cell;apply(Keep tx 72).
- pose proof(Bounds tx 72 (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))));lia.
- lia.
- lia.
- unfold segment_apart;lia.
- intros p len Seg;exact(Apart tx 72 p len(or_intror(conj eq_refl eq_refl))Seg).
- unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Adr:table_address final=table_address r)by(pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(gas_cell s tx 40=Word(table_address r))in S0;change(gas_cell t tx 40=Word(table_address final))in S1;congruence).
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Query:forall a,query_words key(table_bytes r)a ->exists b n,regular b n /\contained_word b n a).
{ intros a (j & J & ->);change(table_bytes r=52)in W;rewrite W in J;exists key,64;split;[apply Qzdf9.active_key_region|].
unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(Al:aligned 3 key)by(apply aligned_align);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
assert(KeyFit:w2n key+table_bytes r<=dimword 64)by(change(table_bytes r=52)in W;rewrite W;lia).
pose proof(code_lookup_row_array_origin s t hp h tx key r final rv regular M H A Max Sk ltac:(lia) Fit Ts Slot R Rt Adr Apart
(fun b len O=>Bounds b len(or_introl(or_introl O))) Query KeyFit Safe Run)as Origin.
intros top q Qt QR QS.
assert(Id:q=final)by(apply(reusable_address_unique t top h q final QR (fresh_instance_is_reusable t h final Rt));pose proof(proj2 SlotT)as Fd;change(gas_cell t tx 40=Word(table_address final))in Fd;congruence).
subst q;exact(read_mark_relocated_segments s t hp h X r final H PH Rt Adr Origin(Cover hp r H Row(proj2 Slot))).
Qed.
End Qz19fe.

Module Qz19ff.
Import Base Classical.
Import words.
Import panSem.
Import Qz166c Qz175c Qz19b6 Qz19e2 Qz162 Qz39b Qz67b Qz18b3 Qzd6c Qzdea Qz9fa Qz9f7 Qz9fd Qzefa.
Open Scope N_scope.

Definition first_beacon_storage_regions {F}(s:state 64 F)(dir buf packet b:word 64)(n:N):=
88<=w2n b /\24<=n /\(forall hp,heap_ptr_at s hp ->w2n b+n<=w2n hp) /\
segment_apart b n packet 96 /\(w2n b+n<=w2n dir \/w2n buf<=w2n b).




Lemma first_beacon_storage_row {F}(s:state 64 F)hp dir buf packet r b n:
heap_ptr_at s hp ->reusable_instance_ready s hp r ->w2n buf<=w2n(table_address r) ->
instance_segments r b n ->segment_apart b n packet 96 ->first_beacon_storage_regions s dir buf packet b n.
Proof.
intros H Ready Low Piece Away;pose proof(reusable_table_start s hp r b n Ready Piece)as Floor.
destruct Ready as(Base & Width & Wide & Live);pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Piece)as(L & Size & End).
assert(High:w2n buf<=w2n b)by lia;unfold first_beacon_storage_regions;refine(conj L(conj Size(conj _(conj Away(or_intror High))))).
intros top P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact End.
Qed.







Lemma first_beacon_regions_before_packet {F}(s:state 64 F)dir buf packet floor scratch:
112<=floor ->floor<=w2n dir ->floor<=w2n packet ->
88<=w2n scratch ->w2n scratch+52<=floor ->
88<=w2n buf ->w2n buf+64<=w2n packet ->
(forall hp,heap_ptr_at s hp ->w2n packet<=w2n hp) ->
let X:=first_beacon_storage_regions s dir buf packet in
X(n2w 88)(floor-88) /\X scratch 52 /\X buf 64.
Proof.
intros Low Dir End Slo Shi Blo Bhi Fits X.
assert(Before:forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
(w2n b+n<=w2n dir \/w2n buf<=w2n b) ->X b n).
{ intros b n L Size Bound Side;refine(conj L(conj Size(conj _(conj(or_introl Bound)Side)))).
intros hp H;specialize(Fits hp H);lia. }
split;[|split];apply Before;change(w2n(n2w 88:word 64))with 88;try lia;try(left;lia);right;lia.
Qed.
End Qz19ff.
