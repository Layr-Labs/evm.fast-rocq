From Candidate Require Import ProofBatch0079 ProofBatch0113 ProofBatch0104 ProofBatch0053 ProofBatch0067 ProofBatch0046 ProofBatch0051 ProofBatch0039 ProofBatch0012 ProofBatch0011 ProofBatch0002 ProofBatch0044 ProofBatch0040 ProofBatch0006 ProofBatch0000 ProofBatch0003 ProofBatch0013 ProofBatch0023 ProofBatch0045 ProofBatch0070 ProofBatch0069 ProofBatch0068 ProofBatch0066 ProofBatch0057 ProofBatch0056 ProofBatch0054 ProofBatch0111 ProofBatch0033 ProofBatch0052 ProofBatch0028 ProofBatch0062 ProofBatch0073 ProofBatch0078 ProofBatch0080 ProofBatch0112 ProofBatch0076 ProofBatch0061 ProofBatch0055 ProofBatch0037 ProofBatch0038 ProofBatch0004 ProofBatch0021 ProofBatch0036 ProofBatch0029 ProofBatch0075 ProofBatch0074 ProofBatch0014 ProofBatch0060 ProofBatch0018 ProofBatch0024 ProofBatch0047 ProofBatch0001 ProofBatch0035 ProofBatch0010 ProofBatch0032 ProofBatch0026 ProofBatch0088 ProofBatch0093 ProofBatch0103 ProofBatch0071 ProofBatch0084 ProofBatch0094 ProofBatch0102 ProofBatch0110 ProofBatch0089 ProofBatch0077 ProofBatch0049 ProofBatch0020 ProofBatch0059 ProofBatch0064 ProofBatch0009 ProofBatch0087 ProofBatch0007 ProofBatch0058 ProofBatch0091 ProofBatch0025 ProofBatch0034 ProofBatch0092 ProofBatch0082 ProofBatch0096 ProofBatch0097 ProofBatch0095 ProofBatch0099 ProofBatch0101 ProofBatch0100 ProofBatch0085 ProofBatch0083 ProofBatch0072 ProofBatch0019 ProofBatch0063 ProofBatch0086 ProofBatch0098 ProofBatch0022 ProofBatch0081 ProofBatch0043 ProofBatch0005 ProofBatch0105 ProofBatch0106 ProofBatch0107 ProofBatch0108.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qz2b80.
Import Qz1a20 Qz2b70 Qz26a7.
Import Qz2b74 Qz2b68.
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

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Qz15cc Qz2b6f Qz2b75 Qz2b6a Qz2b76 Qz2a2d Qz684 Qz15d1 Qz15d0.
Theorem merge_old_allocate {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped u ->w2n msg+176<=w2n packet ->
merge_more origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(state_frame u) ->
evaluate(allocate_merge_inner,u)=(None,w) ->state_frame en=state_frame w ->
mapped en /\Inv en /\merge_record_cells en bs tx bw ow /\(old_sides en tx msg owns limit /\builder_index_origin origin en) /\traced_directory origin en dir limit /\
(forall top,heap_ptr_at en top ->limit<=w2n top) /\
(forall a,system_early_catalog_cells pl bo a ->memory en a=memory origin a).
Proof.
intros bytes owns Inv Mu Gap (Live & Cells & (Side & Orig) & Old & Floor & _ & Early) Alloc Fr.
destruct(returning_local_call u w(Some(strlit "binner"))_ _ Alloc)as(body & ls & rt & rv & t & (vs & Args & Lookup & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & K & C).
set(s:=set_locals ls(dec_clock u))in *.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(growing_runtime_catalog_frame (state_frame u) s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(fresh_inner_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final & Same).
pose proof(constructor_keeps_merge_records s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp & old & fresh & warm & H & A & Hi & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(runtime_builder_write_counts s bs tx msg fence first owns Groups)as(h & r & d & ac & sc & H' & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
destruct(returned_record_constructor s t hp 32 32 4 rv M H ltac:(lia) Hi A ltac:(vm_compute;reflexivity) K C Run)
as(_ & top & End & Al & Size & New).
pose proof(constructor_heap_prefix s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(run_keeps_key key _ Closed (_,s)(proj1 M) Checked _ _ Run). }
assert(E:state_frame en=state_frame t)by(now rewrite Fr).
assert(Grow:w2n hp<=w2n top)by lia.
assert(Stop:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite E;exact End).
assert(De:memaddrs en=memaddrs u)by exact(eq_trans(f_equal(@memaddrs 64 F)E)Dom).
assert(Be:be en=be u)by exact(eq_trans(f_equal(@be 64 F)E)Byte).
assert(Keys:globals en=globals t)by exact(f_equal (@globals 64 F) E).
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->contained_word p n x ->memory en x=memory u x).
{ intros p l x _ _ L Wd;rewrite(f_equal(fun st=>memory st x)E : memory en x=memory t x).
apply Keep;unfold contained_word in Wd;pose proof(Floor hp H);lia. }
split;[change(mapped(state_frame en));rewrite E;exact(mapped_preserved _ _ _ _ Run M)|].
split;[exact(growing_runtime_catalog_frame t en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Final)|].
split;[change(merge_record_cells(state_frame en)bs tx bw ow);rewrite E;exact Rec|].
split.
- destruct Live as(G & h0 & _ & _ & _ & _ & _ & ix & P & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split.
2:{ refine(builder_index_origin_trans origin (state_frame u) en Orig _).
assert(h0=hp)by(change(heap_ptr_at s h0)in P;unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst h0.
exact(old_side_account_origin (state_frame u) en tx msg owns limit hp top ix H Stop Grow Name Ix Side De Be
ltac:(rewrite Keys;exact(Names (builder_index_name false) ltac:(cbn;tauto))) Low). }
exact(sides_keep (state_frame u) en bs tx msg fence first owns limit h0 ix G P
ltac:(left;left;right;auto) ltac:(left;right;auto) Name Ix Side De Be
ltac:(rewrite Keys;exact(Names (builder_index_name false) ltac:(cbn;tauto))) Low).
- split;[exact(traced_directory_keep origin (state_frame u) en hp top dir limit Mu H Stop Grow De Be
ltac:(rewrite Keys;exact(Names (strlit "bal_accounts") ltac:(cbn;tauto))) Low Old)|split].
+ intros q Q;unfold heap_ptr_at in Stop,Q;rewrite Stop in Q;injection Q as <-;exact(N.le_trans _ _ _ (Floor hp H) Grow).
+ intros x X;exact(eq_trans(f_equal(fun st=>memory st x)E)(eq_trans(Same x X)(Early x X))).
Qed.
End Qz2b80.

Module Qz2b81.
Import Qz1a20 Qz2b70 Qz26a7.
Import Qz2b77.
Import Qz2b74 Qz2b68.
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

Import Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz14f1 Qz154f.
Import Qz1554.
Import Qz2a2a Qz1758 Qz2a2d Qz15bd Qz1553 Qzdea Qz11fa Qzd68 Qz1599.
Import Qz2b6a Qz2b6b.
Import Qz2f5 Qz2a2e Qz15c3 Qz15c7 Qz15c0 Qz15bf.
Local Abbreviation body:=(function_body guestFn_htab_union_into).
Import Qz2b6c Qz2b6e Qz19b1 Qz1a89.
Import Qz2b6f Qz2b75 Qz1a8f Qz1a8e Qz696.

Import Qz2b76 Qz2b7c Qz1a91 Qz2a9e Qz1a8d Qz15bb Qz68d Qz15ce Qz15d1 Qz992 Qz161.
Local Abbreviation set_body:=(function_body guestFn_htab_set).

Import Qz2b7d Qz2b7f Qz2b80 Qz2a2c Qz18ac.
Theorem merge_old_return {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=merge_more y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h) in
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
reached(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state y h regions bs tx arr old others ->seed_facts y h old others Src bs tx bw ow ->
Inv y ->root_known_empty y bw ->w2n msg+176<=w2n packet ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
prior_frontier z bs dir h /\(forall top,heap_ptr_at z top ->w2n h<=w2n top) /\merge_target_floor z bs arr /\Inv z /\carries_residents y z dir /\builder_index_origin y z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run.
refine(merge_old_loop initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret M At Ry Top Seed Live Empty _ Run).
intros u w en fin new bw0 ow0 key rv Mu Start <- <- Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(merge_old_allocate y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow (w2n h)
Mu Gap Start Alloc Frame)as(Me & Before & Cells & Side & Old & Limit & Early).
assert(Key:indexed_row_key en ow key).
{ change(indexed_row_key(state_frame en)ow key);rewrite Frame;exact Row. }
destruct(storage_outer_set_return en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After & Same).
pose proof(insertion_keeps_merge_records en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(old_setter y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Build_record_table 32 20 24 32) bw key new rv(w2n h)owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto) Me(proj1 Before)(proj2 Before)
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)
ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])
Tab K V StoreRun Side Old(proj2 After))as((SideT & TraceT) & OldT & Grow).
destruct Start as(_ & _ & _ & _ & Floor & Term & _).
pose proof(Floor new Hp)as Age.
pose proof After as(G & hp & _ & _ & _ & _ & _ & ix & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split;[exact Age|].
split;[exact(growing_runtime_catalog_frame fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(builder_index_origin_trans y fin (state_frame fin) TraceT (builder_index_origin_frame _ _ eq_refl))].
exact(sides_keep fin (state_frame fin) bs tx msg fence first owns (w2n h) hp ix G H
ltac:(left;left;right;auto) ltac:(left;right;auto) Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(traced_directory_keep y fin (state_frame fin) hp hp dir (w2n h)
(mapped_preserved _ _ _ _ StoreRun Me) H H (N.le_refl _) eq_refl eq_refl eq_refl ltac:(intros;reflexivity) OldT)|].
split;[|split].
+ destruct(proj1 Before)as(h0 & _ & _ & _ & Ptr & _).
intros q Q;exact(N.le_trans _ _ _ (Limit h0 Ptr)(Grow h0 q Ptr Q)).
+ exact(Values _ Term Age).
+ intros a A;exact(eq_trans(Same a A)(Early a A)).
Qed.
End Qz2b81.

Module Qz2b82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz15bf Qz6b5 Qz13e7 Qzdb Qz3 Qz2f5 Qz1 Qz46 Qz1158 Qz15ce Qz17 Qz15d3 Qzc30 Qz67e Qzefa Qz15bb Qzd6c Qzf0b Qz67b Qz1554 Qz9fd Qzd65 Qz1a91 Qz6b0 Qz162 Qzd66 Qz889 Qze55 Qze1d Qz1444.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz18ac.
Theorem bound_query_index {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) br dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
record_offset br<>72 ->linked_block_index s bs ->linked_block_index t bs.
Proof.
intros BsO TxO FenceO M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin D Operand ArgD Key Val Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((Ddom & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
assert(NDold:List.NoDup(map table_address old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.

destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\reusable_instance_ready s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(block_query_at_row s hp tx br owns key owns (pre++tail) target fresh Operand Dw (fun _ _ H=>H) Tx FreshPeer)as(Fit & Q).
destruct(mixed_ordered_insertion s t hp owns pre target tail key value ret M ltac:(congruence) Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0 & item & Entry & Slot & R & Size).
unfold heap_ptr_at in Entry;rewrite Ptr in Entry;injection Entry as <-.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block In)as(xs & r & ys & E & Sq & _).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(reusable_address_unique s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Qs;pose proof(proj2 Slot)as V;cbn[account_index_table record_offset]in Qs;congruence. }
subst item.
assert(Ne:table_address target<>table_address r).
{ refine(bound_rows_distinct s bs _ old Block NDold br account_index_table _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:truncate_row t hp r).
{ apply(truncate_row_segments s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++replace_arrays target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold gas_cell;rewrite(W bs 80 _ BsO);[exact(proj2 Slot)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2b82.

Module Qz2b83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz6b5 Qzdb Qz3 Qz1 Qz46 Qz1158 Qz1a89 Qz17 Qz19b1 Qz7e Qz50 Qzefa Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz162 Qzd66 Qze55 Qze1d Qz1444.
Open Scope N_scope.
Import alignment.

Import SourceSemantics Parameters.
Import extra.
Import asm.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

(* a union into a group member outside the block rows (an inner storage table) keeps top_state; the
   destination is replaced by its new arrays and every other member's segments are unchanged *)
Theorem inner_union_index {F}(initial s en fin t:state 64 F) hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached Qz1d.entry_call initial union_body en ->
state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "src")(table_address src) ->has_word en(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready s hp dst ->
top_state s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD Top Run(h & item & Entry & Slot & R & Size).
destruct(inner_union_step initial s en fin t hp owns bs ts arr old o1 dst o2 src rv
M Root Fen Ft Src Dst Peer Width ReadyD Top Run)as(top & a & Grow & (P & _ & _ & _ & _ & _ & _ & Post & _) & _ & Keep).
destruct Top as(Ptr & _ & _ & _ & _ & Block & _ & _ & Gr & _ & _ & Bounds & _ & _ & _ & O & _).
unfold heap_ptr_at in Entry,Ptr;rewrite Ptr in Entry;injection Entry as <-.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block In)as(xs & r & ys & E & Sq & _).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Id:item=r).
{ apply(reusable_address_unique s hp hp item r(proj1 R)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl Member))))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(D0 & _ & B0 & _).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Ft,<-Fen;exact D0).
assert(Byte:be t=be s)by(change(be(state_frame t)=be(state_frame s));rewrite Ft,<-Fen;exact B0).
assert(L:truncate_row t hp r).
{ apply(truncate_row_segments s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;split;[apply in_or_app;auto|exact Seg]|exact C]. }
exists top,r;split;[exact P|split;[|exact(conj(conj(fresh_instance_is_reusable t top r(Post r Member))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold gas_cell;rewrite(Keep bs 80 _ (or_introl O));[exact(proj2 Slot)|].
pose proof(Bounds bs 80 O);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2b83.

Module Qz2b84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qzd62 Qzdb Qze58 Qz3 Qz6ac Qzd68 Qz46 Qz15cc Qz15bd Qz1158 Qz17 Qz15d0 Qz15d1 Qz2b76 Qz2a2d Qz50 Qz6af Qz684 Qz15bc Qzdea Qz5 Qz67b Qz9fd Qz162 Qze55.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Theorem merge_allocate_index {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=@growing_runtime_catalog F bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped u ->w2n msg+176<=w2n packet ->
merge_more origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(state_frame u) ->
evaluate(allocate_merge_inner,u)=(None,w) ->state_frame en=state_frame w ->
linked_block_index u bs ->linked_block_index en bs.
Proof.
intros bytes owns Inv Mu Gap (Live & Cells & Side & Old & Floor & _ & Early) Alloc Fr.
destruct(returning_local_call u w(Some(strlit "binner"))_ _ Alloc)as(body & ls & rt & rv & t & (vs & Args & Lookup & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & K & C).
set(s:=set_locals ls(dec_clock u))in *.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(growing_runtime_catalog_frame (state_frame u) s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(fresh_inner_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final & Same).
pose proof(constructor_keeps_merge_records s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp & old & fresh & warm & H & A & Hi & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(runtime_builder_write_counts s bs tx msg fence first owns Groups)as(h & r & d & ac & sc & H' & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
destruct(returned_record_constructor s t hp 32 32 4 rv M H ltac:(lia) Hi A ltac:(vm_compute;reflexivity) K C Run)
as(_ & top & End & Al & Size & New).
pose proof(constructor_heap_prefix s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
intro Link.
apply(block_index_frame t en bs ltac:(now rewrite Fr)).
destruct(block_index_frame u s bs eq_refl Link)as(h0 & item & P0 & Slot & R & W).
unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-.
exists top,item;split;[exact End|split].
- split;[rewrite Dom;exact(proj1 Slot)|].
unfold gas_cell;rewrite Keep;[exact(proj2 Slot)|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact W].
apply(widen_truncate_row t hp top item ltac:(lia)).
apply(truncate_row_segments s t hp item R Dom Byte).
intros b len x Seg Cx.
destruct(proj1 R)as(Bi & _ & Si & Ri).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len Seg).
apply Keep;unfold contained_word in Cx;lia.
Qed.
End Qz2b84.

Module Qz2b85.
Import Qz1a20 Qz2b70 Qz26a7.
Import Qz2b74 Qz2b68.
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
Import Qzd6b Qz6b5 Qz2b82 Qzd62 Qz3 Qz992 Qz161 Qzd68 Qz15bd Qz1158 Qz15ce Qz2b83 Qz17 Qz2b84 Qz2b7c Qz2b80 Qz2b76 Qz2b6a Qz2b7d Qz2b7f Qz2b75 Qz2a2d Qz19b1 Qz7e Qz50 Qz1d Qz2a9e Qz1a8e Qz2a2c Qz1a91 Qz6b0 Qz162 Qz889.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_htab_union_into).
Local Abbreviation set_body:=(function_body guestFn_htab_set).

Theorem merge_old_return_index {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=merge_more y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h) in
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
reached(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state y h regions bs tx arr old others ->seed_facts y h old others Src bs tx bw ow ->
Inv y ->root_known_empty y bw ->w2n msg+176<=w2n packet ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
linked_block_index y bs ->linked_block_index z bs.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run Link.
pose proof Top as(Ptr & _).
pose proof Seed as(Cb & Co & _).
assert(Init:More(state_frame y)).
{ pose proof(growing_runtime_catalog_frame y (state_frame y) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(bouter_row y h regions bs tx arr old others bw Top Cb)as(rb & I & Addr & Sz & Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G & hp & parts & records & zones & os & fs & ix & H & Dir & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
assert(hp=h)by(change(heap_ptr_at y hp)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(sides_seed _ _ _ _ _ _ _ h ix G H Name Ix)(builder_index_origin_frame y (state_frame y) eq_refl))|].
split;[exact(traced_directory_seed y (state_frame y) _ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold heap_ptr_at in Q,H;rewrite H in Q;injection Q as <-;lia.
- split;[|intros;reflexivity].
rewrite <-Addr in Empty|-*;exact(proj1(empty_block_registry y h rb _ _ Rb Empty)). }
clear Ptr. set(J:=fun st=>More st /\linked_block_index st bs).
assert(End:J(state_frame z)).
{ refine(merge_companion_steps initial x y z h regions bs tx arr old others Src bw ow ret J (w2n h)
M At Ry Top Seed (conj Init(block_index_frame y (state_frame y) bs eq_refl Link)) _ _ _ Run).
- intros w v (V & _) E _;injection E as <-.
exact(merge_more_floor y (state_frame w) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu (Start & Li) B0 O0;injection B0 as <-;injection O0 as <-.
intros Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(merge_old_allocate y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow (w2n h)
Mu Gap Start Alloc Frame)as(Me & Before & Cells & Side & Old & Limit & Early).
assert(Key:indexed_row_key en ow key).
{ change(indexed_row_key(state_frame en)ow key);rewrite Frame;exact Row. }
assert(ReadIx:linked_block_index(state_frame fin)bs).
{ apply(block_index_frame fin (state_frame fin) bs eq_refl).
refine(bound_query_index en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Build_record_table 32 20 24 32) bw key new rv owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto) Me(proj1 Before)(proj2 Before)
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)
ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])
Tab K V StoreRun ltac:(discriminate) _).
exact(merge_allocate_index y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow (w2n h)
Mu Gap Start Alloc Frame (block_index_frame (state_frame u) u bs eq_refl Li)). }
assert(Step:w2n h<=w2n new /\More(state_frame fin)).
{
destruct(storage_outer_set_return en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After & Same).
pose proof(insertion_keeps_merge_records en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(old_setter y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Build_record_table 32 20 24 32) bw key new rv(w2n h)owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto) Me(proj1 Before)(proj2 Before)
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)
ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])
Tab K V StoreRun Side Old(proj2 After))as((SideT & TraceT) & OldT & Grow).
destruct Start as(_ & _ & _ & _ & Floor & Term & _).
pose proof(Floor new Hp)as Age.
pose proof After as(G & hp & _ & _ & _ & _ & _ & ix & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split;[exact Age|].
split;[exact(growing_runtime_catalog_frame fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(builder_index_origin_trans y fin (state_frame fin) TraceT (builder_index_origin_frame _ _ eq_refl))].
exact(sides_keep fin (state_frame fin) bs tx msg fence first owns (w2n h) hp ix G H
ltac:(left;left;right;auto) ltac:(left;right;auto) Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(traced_directory_keep y fin (state_frame fin) hp hp dir (w2n h)
(mapped_preserved _ _ _ _ StoreRun Me) H H (N.le_refl _) eq_refl eq_refl eq_refl ltac:(intros;reflexivity) OldT)|].
split;[|split].
+ destruct(proj1 Before)as(h0 & _ & _ & _ & Ptr & _).
intros q Q;exact(N.le_trans _ _ _ (Limit h0 Ptr)(Grow h0 q Ptr Q)).
+ exact(Values _ Term Age).
+ intros a A;exact(eq_trans(Same a A)(Early a A)).
}
exact(conj(proj1 Step)(conj(proj2 Step)ReadIx)).
- intros st en fin hp os o1 dst o2 src rv Site Frame S D Peer Width Ready Tx Body Age (A & I).
split;[exact(merge_more_union initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M Site Frame S D Peer Width Ready Tx Body Age A)|].
exact(inner_union_index initial st en fin (state_frame fin) hp regions bs tx arr os o1 dst o2 src rv
M Site Frame eq_refl S D Peer Width Ready Tx Body (block_index_frame (state_frame st) st bs eq_refl I)). }
exact(block_index_frame (state_frame z) z bs eq_refl (proj2 End)).
Qed.
End Qz2b85.

Module Qz2b86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz6b5 Qzd62 Qzdb Qz3 Qz1 Qzd68 Qz46 Qz1158 Qz17 Qz15c4 Qz7e Qzefa Qz15bb Qzf0b Qz67b Qz1554 Qz9fd Qz1d Qz1a91 Qz6b0 Qz162 Qzd66 Qz889 Qze55 Qze1d Qz1444.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Theorem bound_union_index {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached Qz1d.entry_call initial union_body s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
record_offset br<>72 ->linked_block_index s bs ->linked_block_index t bs.
Proof.
intros owns M At (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin Tin Width D S ArgD ArgS Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((Ddom & Dptr) & Dw & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & source & after & Fresh & ((_ & Sptr) & Sw & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
assert(NDold:List.NoDup(map table_address old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q;clear I.
destruct(mixed_ordered_union initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)
Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).

intros Off(h0 & item & Entry & Slot & R & Size).
unfold heap_ptr_at in Entry;rewrite Ptr in Entry;injection Entry as <-.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block In)as(xs & r & ys & E & Sq & _).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(reusable_address_unique s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
assert(Ne:table_address target<>table_address r).
{ refine(bound_rows_distinct s bs _ old Block NDold br account_index_table _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:truncate_row t hp r).
{ apply(truncate_row_segments s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++replace_arrays target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold gas_cell;rewrite(W bs 80 _ ltac:(left;left;left;left;auto));[exact(proj2 Slot)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2b86.

Module Qz2b87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz15c9 Qz6b5 Qz2b86 Qzd62 Qzdb Qz3 Qz992 Qzd68 Qz15bd Qz1158 Qz17 Qz19d Qz7e Qz50 Qz9fd Qz1d Qz6b0 Qzd66 Qz143e.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Theorem direct_union_index {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz1d.entry_call initial (union_field_call off)s ->List.In off [24;8;40;16;48] ->
Inv s ->evaluate(union_field_call off,s)=(None,t) ->linked_block_index s bs ->linked_block_index t bs.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(matched_withdrawal_rows off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(growing_runtime_catalog_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intro Link.
assert(Ne:record_offset br<>72).
{ rewrite Bo;cbn[List.In]in Off;repeat destruct Off as[<-|Off];[discriminate|discriminate|discriminate|discriminate|discriminate|contradiction]. }
apply(block_index_frame end_ t bs Exit).
exact(bound_union_index initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val
M Site Ge Ce Brow Tr Width De Se Dst Src Body Ne(block_index_frame s en bs Entry Link)).
Qed.
End Qz2b87.

Module Qz2b88.
Import Qz1a20.
Import Qz2b71.
Import Qz162.
Import Qz2b77.
Import Qz2b7d.
Import Qz2b68 Qz2b69.
Import Qz2ff.
Import Qz516.
Import Qzd68 Qz19b6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1554 Qz15b9 Qz15bc Qz14fd Qz5f6 Qz5f5 Qzd6c Qzf0b Qz162 Qz154f Qz14e3 Qz183 Qz1599 Qz1a3 Qz50 Qz17 Qz1d Qz3 Qz5 Qz19d Qz7e Qz1 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import panLang.
Import Qz15bd Qz1438 Qz143e Qz1437 Qz684 Qz8c Qz431 Qz2a0.

Import Qz992 Qz4be Qz15ca Qz2a37 Qz2a36 Qzd6b Qzd62.

(* Reuse the exact state reached by the row proof.  The storage directory
   remains empty through all five direct unions when the source list is nil. *)
Import Qz6b0 Qz2b7e Qz2b81 Qz1a91 Qz19b1 Qz161.
Import Qz2b85 Qz2b87 Qz1158.
Theorem merge_from_empty_block_floor {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
w2n msg+176<=w2n packet ->Inv x ->
top_state x hp regions bs tx arr old others ->seed_facts x hp old others Src bs tx bw ow ->root_known_empty x bw ->
(linked_block_index x bs ->linked_block_index z bs) /\
(exists bound,w2n hp<=w2n bound /\prior_frontier z bs dir bound /\forall top,heap_ptr_at z top ->w2n bound<=w2n top) /\
merge_target_floor z bs arr /\Inv z /\carries_residents x z dir /\builder_index_origin x z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 T0 F0 Empty0.
pose proof At as At0;pose proof(route_reaches _ _ _ _ _ Route)as Ry.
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
destruct(seed_empty_step initial x u1 hp regions bs tx arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32) Src bw ow
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T0 F0 Empty0 R1)as(h1 & o1 & L1 & T1 & F1 & Empty1).
destruct(seed_empty_step initial u1 u2 h1 regions bs tx arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32) Src bw ow
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T1 F1 Empty1 R2)as(h2 & o2 & L2 & T2 & F2 & Empty2).
destruct(seed_empty_step initial u2 u3 h2 regions bs tx arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8) Src bw ow
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T2 F2 Empty2 R3)as(h3 & o3 & L3 & T3 & F3 & Empty3).
destruct(seed_empty_step initial u3 u4 h3 regions bs tx arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32) Src bw ow
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T3 F3 Empty3 R4)as(h4 & o4 & L4 & T4 & F4 & Empty4).
destruct(seed_empty_step initial u4 u5 h4 regions bs tx arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8) Src bw ow
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T4 F4 Empty4 R5)as(h5 & o5 & L5 & T5 & F5 & Empty5).
split.
{ intro Index0.
pose proof(direct_union_index initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto) G0 R1 Index0)as Index1.
pose proof(direct_union_index initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto) G1 R2 Index1)as Index2.
pose proof(direct_union_index initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto) G2 R3 Index2)as Index3.
pose proof(direct_union_index initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto) G3 R4 Index3)as Index4.
pose proof(direct_union_index initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto) G4 R5 Index4)as Index5.
exact(merge_old_return_index initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret
M At0 Ry T5 F5 G5 Empty5 Room Run Index5). }
destruct(merge_old_return initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret
M At0 Ry T5 F5 G5 Empty5 Room Run)as(Frontier & FinalBound & Band & Final & Carry & Trace & K).
split;[exists h5;split;[lia|exact(conj Frontier FinalBound)]|].
split;[exact Band|].
split;[exact Final|split].
{ intros area Areas0.
pose proof(direct_union_carries initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto) G0 R1 area Areas0)as Areas1.
pose proof(direct_union_carries initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto) G1 R2 area Areas1)as Areas2.
pose proof(direct_union_carries initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto) G2 R3 area Areas2)as Areas3.
pose proof(direct_union_carries initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto) G3 R4 area Areas3)as Areas4.
pose proof(direct_union_carries initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto) G4 R5 area Areas4)as Areas5.
exact(Carry area Areas5). }
split.
{
pose proof(direct_union_account_origin initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto) G0 R1)as O1.
pose proof(direct_union_account_origin initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto) G1 R2)as O2.
pose proof(direct_union_account_origin initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto) G2 R3)as O3.
pose proof(direct_union_account_origin initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto) G3 R4)as O4.
pose proof(direct_union_account_origin initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto) G4 R5)as O5.
exact(builder_index_origin_trans x u1 z O1
(builder_index_origin_trans u1 u2 z O2
(builder_index_origin_trans u2 u3 z O3
(builder_index_origin_trans u3 u4 z O4
(builder_index_origin_trans u4 u5 z O5 Trace))))). }
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.

Theorem merge_from_empty_block {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
w2n msg+176<=w2n packet ->Inv x ->
top_state x hp regions bs tx arr old others ->seed_facts x hp old others Src bs tx bw ow ->root_known_empty x bw ->
(linked_block_index x bs ->linked_block_index z bs) /\
Inv z /\carries_residents x z dir /\builder_index_origin x z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G T Seed Empty.
destruct(merge_from_empty_block_floor initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow
M At Route Run Room G T Seed Empty)as(Index & _ & _ & Rest).
exact(conj Index Rest).
Qed.
End Qz2b88.

Module Qz2b89.
Import Qz1a20.
Import Qz2b68 Qz2b69.
Import Qz1437.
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

Import Qz19b1 Qz1175 Qz1edc Qz2a19 Qz1822 Qz9ec.

Import Qz2a9b Qz1a8d Qz15e6 Qz211a Qz2a9c Qz19ae.

Import Qz2a9d Qz1a91 Qz2a9e Qz26ba Qz1a52 Qz161.

Import Qz2a9f Qz2aa0 Qzf0b Qz171d Qz1a40 Qz19b6 Qzd78 Qz162.

Definition merge_records (bs tx b:word 64)(n:N):=(b=bs /\n=80) \/ (b=tx /\n=72).

Import Qz2a8d Qz266e Qz1a11 Qz1a27 Qz2671 Qzefa Qz9f7.
Import Qz2aa1 Qz2aa3 Qz1654.
Import Qz175c Qz2b88 Qz15bd Qzd6b Qzd68 Qzd62 Qz1599 Qz19b6.
Import Qz1158.
Import Qz2640.
Definition merge_protected (bs tx:word 64)(extra:word 64->N->Prop) (b:word 64) k:=
merge_records bs tx b k \/ (b=n2w 88 /\k=w2n bs+80-88) \/extra b k.

Import Qz1554.
Theorem merge_registered_catalog {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (extra:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
runtime_tables_owning s bs tx msg fence first extra ->
(forall r,List.In r sources ->table_bytes r=32 ->apart_from extra r) ->
(forall p k,extra p k ->w2n msg+176<=w2n p ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor p k ->
runtime_catalog_apart_from_packet z bs pl rows n bo arr tx log buf cell dir floor p k) /\
(exists region:word 64->N->Prop,(forall b k,merge_protected bs tx extra b k ->region b k) /\
owns_kept region s z /\merge_final_top z region bs tx arr) /\
rows_at_base z bs arr /\owns_kept(merge_gap bs arr)s z /\
(linked_block_index s bs ->linked_block_index z bs) /\
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z /\
carries_residents s z dir /\builder_index_origin s z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory s a.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
destruct(indexed_storage_workspace_layout s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & _).
pose proof(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(runtime_combine s bs tx msg fence first owns (fun _ _=>False) extra
(runtime_subset s bs tx msg fence first (fun b k=>owns b k \/False) owns (proj1 Reg) ltac:(intros b k [J|J];[exact J|contradiction])) Extra)as Combined.
destruct Reg as(_ & top & parts & records & zones & os & fs & ix & Pt & _ & Os & _ & Gr & Strong & _).
pose proof Combined as(hp & old & fresh & warm & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Old & Fresh & _ & Group & ND & Bounds).
assert(Eh:hpt=hp)by(unfold heap_ptr_at in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold heap_ptr_at in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(reusable_rows_unique s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->instance_ready s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=merge_protected bs tx extra).
assert(Inc:forall b k,Rgn b k ->owns b k \/False \/extra b k).
{ intros b k [[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->apart_from(storage_iterator_segments sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(reusable_address_unique s hp hp r' row (proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(fresh_instance_is_reusable s hp row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(gas_cell s bs 72=panSem.Word(table_address r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->reusable_instance_ready s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(stable_source_match s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:reusable_instance_group s hp (fun b k=>Rgn b k \/storage_iterator_segments sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G & Apart).
split;[exact G|intros b k c l [O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;exact(proj1(nodup_app_inv _ _ ND)). }
assert(Src:forall r,List.In r sources ->table_bytes r=32 ->reusable_instance_ready s hp r /\w2n tx+72<=w2n(table_address r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B & Key & Str & Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min & Ak & An & Ao & _ & Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->table_bytes r=32 ->apart_from Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready & Lo).
pose proof(reusable_segment_above_address s hp r c l Ready Seg).
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
destruct(merge_source_top_apart s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U
(fun b k O=>Bounds b k(Inc b k O)) K L T (or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))
Rows Fields Src Pair Away)as(others & Top & Cover).
destruct(merge_directory_seed s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw & Seed).
destruct(merge_run_route s z ret Run)as(y & Route & Tail).
destruct(merge_words_top_entry initial s y hp _ bs tx arr old others _ bw _ M At Route
(top_add_gap s hp _ bs tx arr old others Top) Seed z ret Tail)as(EndRows & Words & Final & Zero).
(* The merge never inspects the designated protected interval.
    Instantiate its frame separately at each extra region above msg. *)
split.
{ intros p k J LowP GapP.
pose proof(Bounds p k (or_intror(or_intror J)))as(_ & _ & Below).
set(last:=n2w(w2n p+k):word 64).
assert(Len:w2n last-w2n p=k)by(unfold last;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);lia).
assert(Tables:runtime_tables_owning s bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)p last)).
{ refine(runtime_subset s bs tx msg fence first _ _ Combined _).
intros a l [Q|[-> ->]];[left;now left|rewrite Len;right;now right]. }
rewrite <-Len in GapP|-*.
exact(proj2(proj1(proj2(merge_from_empty_block initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first p last ret
hp Rgn old others (registered_storage_table sources) bw (table_address outer)
M At Route Tail LowP (conj Tables GapP) Top Seed (Empty bw(proj1 Seed)))))). }
split;[exists(fun b k=>Rgn b k \/merge_gap bs arr b k);exact(conj(fun b k J=>or_introl J)(conj Words Final))|].
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exact(merge_from_empty_block initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
hp Rgn old others (registered_storage_table sources) bw (table_address outer)
M At Route Tail Room Begin Top Seed (Empty bw(proj1 Seed))).
Qed.
End Qz2b89.

Module Qz2b8a.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.

Definition cache_read_layout (s:S) dir:=
exists hp parts records zones index,
catalog_directory s hp dir parts records zones /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
instance_ready s hp index /\
forall ws item,live_cache s ws item ->forall b len,
directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall c k,instance_segments item c k ->segment_apart b len c k.

(* The first system transaction can relocate cache arrays into the heap
   below the next transaction. Extract disjointness while the storage
   scan still exposes its protected regions and index witness. *)
Lemma scan_item_identity (s:S) ws bs pl msg X item:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data s ws bs pl msg X item ->
forall w q,live_cache s w q ->q=item.
Proof.
intros Name (_ & _ & (_ & Slot) & _ & _ & (h & Ready) & _)
w q (hp & _ & _ & _ & _ & W & (_ & Ptr) & _ & _ & R).
rewrite Name in W;injection W as <-.
refine(reusable_address_unique s hp h q item (fresh_instance_is_reusable _ _ _ R)
(fresh_instance_is_reusable _ _ _ Ready) _).
rewrite Slot in Ptr;now injection Ptr.
Qed.

Theorem scan_read_layout (mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
cache_read_layout s dir.
Proof.
intros (_ & ws & item & W & Data & Peer & _ & _ & hp & parts & records & zones & old & fresh & index &
H & Dir & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _ & _ & _ & Floor & _ & _ &
(_ & _ & Protect) & _) Keys Low Above.
pose proof Dir as(_ & _ & _ & _ & _ & Lists).
exists hp,parts,records,zones,index;refine(conj Dir(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(scan_item_identity s ws bs pl msg X item (eq_trans Keys W) Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High].
- right;destruct Read as[P|I].
+ pose proof(catalog_read_piece_floor s hp dir _ _ _ floor Lists Floor b len P);lia.
+ pose proof(instance_span s hp index b len Ready I);lia.
- destruct Read as[P|I].
+ destruct(Protect c k (conj Seg High))as(Cover & Rows & Zones).
exact(catalog_pieces_apart s hp dir parts records zones c k Lists Cover Rows Zones b len P).
+ exact(proj2(Peer c k (conj Seg High))hp index H Name Ready b len I).
Qed.

Lemma layout_same (s t:S) dir:
state_frame t=state_frame s ->cache_read_layout s dir ->cache_read_layout t dir.
Proof.
intros E (h & ps & rs & zs & ix & Dir & N & R & Gap).
exists h,ps,rs,zs,ix;split;[exact(catalog_directory_same_frame s t h dir ps rs zs E Dir)|].
change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address ix)) /\
instance_ready (state_frame t) h ix /\
forall ws item,live_cache (state_frame t) ws item ->forall b len,
directory_read_piece (state_frame t) h dir ps rs zs b len \/instance_segments ix b len ->
forall c k,instance_segments item c k ->segment_apart b len c k).
rewrite E;exact(conj N(conj R Gap)).
Qed.
End Qz2b8a.

Module Qz2b8b.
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
Import Qz1cba Qz2b65 Qz13e7 Qz50 Qz2b8a Qz5 Qz67b Qz9fd Qz162.
Import Qzefa Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Relocated cache pieces may precede the next transaction. Extract the
   actual storage index while scan_live_regions still covers its arrays. *)
Definition storage_cache_layout (s:S) (bs:word 64) :=
exists hp ix,heap_ptr_at s hp /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\
instance_ready s hp ix /\
forall w q,live_cache s w q ->forall b len c k,
instance_segments ix b len ->instance_segments q c k ->w2n bs<w2n c+k ->
segment_apart b len c k.

Theorem scan_storage_cache_layout (mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->
storage_cache_layout s bs.
Proof.
intros (_ & ws & item & W & Data & Peer & _ & _ & hp & parts & records & zones & old & fresh & index &
H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (_ & ix & Key & _ & Ready & _) & _) & _) Keys.
exists hp,ix;split;[exact H|split;[exact Key|split;[exact Ready|]]].
intros w q Live b len c k I Seg Above.
pose proof(scan_item_identity s ws bs pl msg X item (eq_trans Keys W) Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High];[lia|].
apply(proj1(Peer c k (conj Seg High)) b len);right.
exists hp,ix;auto.
Qed.

Lemma storage_cache_layout_same (s t:S) bs:
state_frame t=state_frame s ->storage_cache_layout s bs ->storage_cache_layout t bs.
Proof.
intro Frame;change(storage_cache_layout(state_frame s)bs ->storage_cache_layout(state_frame t)bs).
now rewrite Frame.
Qed.
End Qz2b8b.

Module Qz2b8c.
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
Import Qz1cba Qz21b1 Qz268e Qz13e7 Qzdb Qz50 Qzefa Qz2b8b Qzf0b Qz5 Qz67b Qz9fd Qz1a40 Qz162 Qz9f7 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The merge needs only the header to identify the arrays later.  The
   backing arrays themselves need not survive writes to the output packet. *)
Definition storage_cache_header (s:S) (bs:word 64) :=
exists ix,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\
read_table_instance s (table_address ix)=ix /\
forall w q,live_cache s w q ->forall b len c k,
instance_segments ix b len ->instance_segments q c k ->w2n bs<w2n c+k ->
segment_apart b len c k.

Lemma storage_cache_header_frame (s t:S) bs:
state_frame t=state_frame s ->storage_cache_header s bs ->storage_cache_header t bs.
Proof.
intro Frame;change(storage_cache_header(state_frame s)bs ->storage_cache_header(state_frame t)bs).
now rewrite Frame.
Qed.

Lemma storage_cache_header_seed (s:S) bs:
storage_cache_layout s bs ->storage_cache_header s bs.
Proof.
intros(h & ix & H & Name & Ready & Apart).
exists ix;exact(conj Name(conj(read_reusable_instance s h ix (fresh_instance_is_reusable s h ix Ready))Apart)).
Qed.

Lemma storage_cache_header_keep (s t:S) bs ws item:
storage_cache_header s bs ->live_cache s ws item ->live_cache t ws item ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall tab,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord tab) ->
forall i,i<=80 ->gas_cell t tab i=gas_cell s tab i) ->
storage_cache_header t bs.
Proof.
intros(ix & Name & Read & Apart) Before After Key Keep.
exists ix;split;[now rewrite Key|split].
- rewrite <-Read at 2;unfold read_table_instance,read_table_word.
now rewrite !Keep by (first [exact Name|lia]).
- intros w q Q;destruct(live_cache_unique t ws item w q After Q)as(-> & ->).
exact(Apart ws item Before).
Qed.

Lemma storage_index_reservation (s:S) bs tx msg fence first owns buf arr hp ix:
runtime_tables_owning s bs tx msg fence first owns ->
storage_index_protected s bs tx buf arr ->scan_headers s msg ->
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->
runtime_tables_owning s bs tx msg fence first (instance_segments ix).
Proof.
intros (h & old & fresh & warm & H & Al & Cap & B & T & F & M & End & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
Protected Headers Ptr Key Ready.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Protected hp old fresh ix Ptr Bl Tr
(fun r I=>proj1(proj1 Group r (in_or_app _ _ _ (or_introl I)))) Key Ready)as(_ & Lower & _).
destruct(Headers hp ix Ptr Key Ready)as(_ & _ & Upper).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;pose proof(proj1(proj1 Group r I))as R;split;[exact R|].
apply apart_instances;apply in_app_or in I as[L|U].
+ intros b len c k Seg;apply(Lower b len c k);right;right;exists r;auto.
+ exact(Upper warm r W U R).
- destruct Ready as(Base & Width & Stride & Contents).
exact(table_contents_segments _ _ _ _ _ _ Contents Base Stride).
Qed.
End Qz2b8c.

Module Qz2b8d.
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
Import Qz25eb Qzdb Qz3 Qz15e6 Qze15 Qz17 Qz2b89 Qz2aa0 Qz2a9d Qz19b1 Qz2aa3 Qz7e Qz50 Qz15f0 Qz1a52 Qz5 Qz696 Qz9fd Qz1d Qz2a9e Qz1654 Qz26ba Qz1a8d Qz1a91 Qz6b0 Qz9f7 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

(* Earlier block inners may still be live when a later transaction is
   merged. Only their headers need to precede the transaction. *)
Definition prior_block_inners {F}(s:state 64 F)hp bs (tx:word 64) old others:=
forall bw,gas_cell s bs 32=panSem.Word bw ->
owned_terminal_table s bw(n2w 20*n2w 8)%w
(fun v=>resident_member s hp others v /\w2n v<w2n tx) /\
(forall r,List.In r old ->table_address r=bw ->linked_or_empty s r).

Theorem history_directory_seed {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:
top_state s hp owns bs tx arr old others ->
storage_iterator_directory s tx hp0 outer sources ->
(forall v,registered_storage_table sources v ->inner_member others v) ->
prior_block_inners s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
w2n tx<=w2n(table_address outer) ->
exists bw,seed_facts s hp old others(registered_storage_table sources)bs tx bw(table_address outer).
Proof.
intros (_ & _ & _ & _ & _ & Old & Fresh & Ready & _ & ND & _)
(_ & (_ & Slot) & R & Terminals) Members Prior Floor Bound.
destruct(source_forall2_left _ _ _ Old (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & InB & (_ & B) & _).
change(gas_cell s bs 32=panSem.Word(table_address br))in B.
destruct(Fresh (Build_record_table 32 20 24 8) ltac:(cbn;tauto))as(tr & InT & (_ & T) & Width & _).
change(gas_cell s tx 32=panSem.Word(table_address tr))in T.
change(table_bytes tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(table_address br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q & I & Addr & W);intro Eq.
assert(Same:q=tr)by(exact(nodup_same_member _ q tr ND (in_or_app _ _ _(or_intror I))
(in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- destruct(Prior _ B)as(Entries & Links).
split.
+ refine(owned_terminal_mono s _ _ _ _ _ Entries).
intros v (Here & Early);split;[exact Here|split;[|intro Eq;rewrite Eq in Early;lia]].
intros(q & I & Addr & _);specialize(Floor q I);rewrite Addr in Floor;lia.
+ split;[|exact Links].
exact(indexed_item_values s hp0 outer sources (proj1 R)
(indexed_values_of_terminals s hp0 outer sources R Terminals)).
Qed.

Theorem history_merge_words {F}(initial s z:state 64 F)ret hp owns bs tx arr old others hp0 outer sources:
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state s hp owns bs tx arr old others ->
storage_iterator_directory s tx hp0 outer sources ->
(forall v,registered_storage_table sources v ->inner_member others v) ->
prior_block_inners s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
w2n tx<=w2n(table_address outer) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
owns_kept owns s z /\merge_final_top z owns bs tx arr.
Proof.
intros M At Top Directory Members Prior Floor Bound Run.
destruct(history_directory_seed s hp owns bs tx arr old others hp0 outer sources
Top Directory Members Prior Floor Bound)as(bw & Seed).
destruct(merge_run_route s z ret Run)as(y & Route & Tail).
destruct(merge_words_top_entry initial s y hp owns bs tx arr old others _ bw _ M At Route
Top Seed z ret Tail)as(_ & Words & Final & _).
exact(conj Words Final).
Qed.

(* Export the populated registry at the preceding merge return before
   transporting it through the caller to the next transaction. *)
Theorem previous_merge_inners {F}(initial s z:state 64 F)ret hp owns bs tx arr old others Src bw ow:
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state s hp owns bs tx arr old others ->seed_facts s hp old others Src bs tx bw ow ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists h rows peers,top_state z h owns bs tx arr rows peers /\
forall later:word 64,w2n h<=w2n later ->prior_block_inners z h bs later rows peers.
Proof.
intros M At Top Seed Run.
destruct(merge_run_route s z ret Run)as(y & Route & Tail).
destruct(merge_registry_entry initial s y hp owns bs tx arr old others Src bw ow
M At Route Top Seed z ret Tail)as(h & rows & peers & src & b & o & Final & Slot & Entries & Links).
exists h,rows,peers;split;[exact Final|].
intros later Limit tab Name;rewrite Slot in Name;injection Name as <-.
split;[|exact Links].
refine(owned_terminal_mono z _ _ _ _ _ Entries).
intros v (Here & _);split;[exact Here|].
destruct Here as(r & I & Addr & Width & Base & Key & Stride & Contents).
destruct(table_contents_segments z h (table_address r) (table_bytes r) (table_stride r)
(table_arrays_at r) Contents Base Stride (table_address r) 88
(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
rewrite Addr in End;lia.
Qed.
End Qz2b8d.

Module Qz2b8e.
Import Qz696 Qzc30.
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
Import Qz2b8d Qzdb Qz9f7 Qz1a8e Qze54 Qz9fd Qze15 Qz15f0 Qz1a8d Qz1654 Qz46 Qz67b Qz161 Qz5 Qz3.
Open Scope N_scope.

Import Qz2b77 Qz19b1 Qz6b0 Qz2a9d Qzc2d Qz6b5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition directory_floor (sys:S) bs (low:word 64):=
exists bw,gas_cell sys bs 32=panSem.Word bw /\
owned_terminal_table sys bw(n2w 20*n2w 8)%w(fun v=>w2n low<=w2n v).

(* Only the directory row itself has to survive publication and marking.
   The allocation boundary may move up during the five direct unions. *)
Lemma directory_floor_from_frontier (z sys:S) h oldOwn bs oldTx arr previous prior dir bound low:
top_state z h oldOwn bs oldTx arr previous prior ->
prior_frontier z bs dir bound ->w2n low<=w2n bound ->
gas_cell sys bs 32=gas_cell z bs 32 ->memaddrs sys=memaddrs z ->
(forall r,List.In r previous ->gas_cell z bs 32=panSem.Word(table_address r) ->
owns_kept(instance_segments r)z sys) ->
directory_floor sys bs low.
Proof.
intros(_ & _ & _ & _ & _ & Rows & _ & Good & _) (_ & bw & Slot & Terms) Age Eq Dom Keep.
destruct(source_forall2_left _ _ _ Rows (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & Ib & (_ & Field) & _).
change(gas_cell z bs 32=panSem.Word(table_address br))in Field.
rewrite Field in Slot;injection Slot as <-.
exists(table_address br);split;[exact(eq_trans Eq Field)|].
refine(owned_terminal_mono sys _ _ _ _ _
(owned_terminal_segment_frame z sys h br _ _ (Good br Ib) Terms Dom (Keep br Ib Field))).
intros v Above;exact(N.le_trans _ _ _ Age Above).
Qed.
End Qz2b8e.

Module Qz2b8f.
Import Qz1a38.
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
Import Qzd6b Qzc2d Qz1cba Qz268e Qz13e7 Qz13e5 Qzd62 Qz266e Qzdb Qz3 Qz2f5 Qz161 Qzd68 Qz46 Qz2671 Qz17 Qz2b89 Qz19d Qz7e Qz2b8c Qz2b8b Qz1a27 Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz19ae Qz5f4 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2b8e Qz2b77 Qz2692 Qz164a Qz164e Qz1a29 Qz1a3f Qz162.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze the builder's private registry before merging. The selected
   directory bound is for this execution and may depend on the five unions. *)
Definition beacon_archive (sys:S) bs pl (arr:word 64) buf item registry regions :=
exists (last:S) origin hp packet X ws msg,
xgroup_inv X origin last hp registry regions packet /\
scan_cache_data last ws bs pl msg X item /\
X (n2w 88)(w2n arr+128-88) /\X buf 64 /\
named_storage_index_covered last X /\storage_index_origin last sys /\
directory_floor sys bs hp /\
(forall top,heap_ptr_at sys top ->w2n hp<=w2n top).

Theorem archive_from_scan (last sys:S) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item:
indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
account_scan_workspace last bs tx buf arr msg owns X ->
scan_cache_data last ws bs pl msg X item ->
storage_index_origin last sys ->
(forall h,heap_ptr_at last h ->directory_floor sys bs h) ->
(forall h top,heap_ptr_at last h ->heap_ptr_at sys top ->w2n h<=w2n top) ->
exists registry regions hp,heap_ptr_at last hp /\accounts_inv last hp dir registry regions X /\
beacon_archive sys bs pl arr buf item registry regions.
Proof.
intros((Runtime & hp & parts & records & zones & old & fresh & index & A & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (origin & registry & regions & Group & Accounts & Private) & Named) & IX) & Covered & _)
(_ & Buffer & Prefix & _) Data Back Floor Grow.
exists registry,regions,hp;split;[exact A|split;[exact Accounts|]].
exists last,origin,hp,packet,X,ws,msg.
exact(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj Back(conj (Floor hp A)
(fun top=>Grow hp top A)))))))).
Qed.
End Qz2b8f.

Module Qz2b90.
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
Import Qzd6b Qzc2d Qz1cba Qz268e Qz13e7 Qz13e5 Qzd62 Qz266e Qzdb Qz3 Qz2f5 Qz161 Qzd68 Qz46 Qz2671 Qz17 Qz2b89 Qz19d Qz7e Qz2b8c Qz2b8b Qz1a27 Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz19ae Qz5f4 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Example storage_header_checks:
forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name true)after_builder_name(function_body guestFn_merge_tx_into_block)=true /\
keeps_key(builder_index_name true)after_builder_name system_mark_dec=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1a29 Qzefa Qz1444.
(* Heap allocation changes across the mark. Retain the identity of the
   index from its header, without requiring readiness at the mark. *)
Definition same_storage_index (s t:state 64 HostMemory.HostMemory):=
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
forall tab,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord tab) ->
forall i,i<=80 ->gas_cell t tab i=gas_cell s tab i.

Lemma same_storage_origin (s t:state 64 HostMemory.HostMemory) bs:
storage_cache_layout s bs ->same_storage_index s t ->storage_index_origin s t.
Proof.
intros(h & ix & Ptr & Name & Live & _) (Key & Keep) top q _ Named Ready.
rewrite Key,Name in Named;injection Named as Eq.
assert(Read:read_table_instance t (table_address ix)=ix).
{ rewrite <-(read_reusable_instance s h ix (fresh_instance_is_reusable s h ix Live)) at 2.
unfold read_table_instance,read_table_word.
now rewrite !Keep by (first [exact Name|lia]). }
rewrite Eq,(read_reusable_instance t top q (fresh_instance_is_reusable t top q Ready))in Read.
subst q;exists h;auto.
Qed.

Lemma same_storage_trans (s t u:state 64 HostMemory.HostMemory):
same_storage_index s t ->same_storage_index t u ->same_storage_index s u.
Proof.
intros(A & B)(C & D);split;[exact(eq_trans C A)|].
intros tab Name i L;exact(eq_trans(D tab(eq_trans A Name)i L)(B tab Name i L)).
Qed.

Theorem merge_storage_identity (initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
storage_index_protected s bs tx buf arr ->scan_headers s msg ->same_storage_index s z.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers.
destruct(indexed_storage_workspace_layout s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & Apart).
pose proof(storage_index_reservation s bs tx msg fence first owns buf arr hpt st (proj1 Reg)
Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->table_bytes r=32 ->apart_from(instance_segments st)r).
{ intros r I Width;apply apart_instances;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(merge_registered_catalog initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(instance_segments st) Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)
as(_ & (region & Inc & Keep & _) & _).
destruct storage_header_checks as(Closed & Check & _).
split;[exact(run_keeps_key _ _ Closed (function_body guestFn_merge_tx_into_block,s)(path_code _ _ (proj1 M) _ _ At) Check _ z Run)|].
intros tab Named i I;rewrite Name in Named;injection Named as <-.
unfold gas_cell;apply(Keep (table_address st) 88 _ (Inc _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))).
pose proof(instance_span s hpt st _ _ Live (or_introl(conj eq_refl eq_refl)))as(_ & Bound).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hpt);lia);lia.
Qed.

Import Qz1 Qz162 Qz29e4 Qz1ad Qz60f Qz2a0 Qzefa Qz1444.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The mark writes packet+40. Only the original header needs to lie
   below the packet. Its relocated arrays can be anywhere in the heap. *)
Theorem merge_storage_header (initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
storage_index_protected s bs tx buf arr ->scan_headers s msg ->storage_cache_layout s bs ->
forall ws item,live_cache s ws item ->live_cache z ws item ->storage_cache_header z bs.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Seed ws item LiveS LiveZ.
destruct(merge_storage_identity initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers)as(Key & Keep).
exact(storage_cache_header_keep s z bs ws item (storage_cache_header_seed s bs Seed) LiveS LiveZ Key Keep).
Qed.

Theorem mark_storage_identity (start s t:S)lower packet hp rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->heap_ptr_at s hp ->valid_heap_mark hp ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n packet+96<=w2n hp ->
(forall tab,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->same_storage_index s t.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Early.
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)
as(_ & _ & _ & _ & _ & _ & _ & Write).
destruct storage_header_checks as(Closed & _ & Check).
pose proof(run_keeps_key _ _ Closed (system_mark_dec,s)(path_code _ _ (proj1 M) _ _ Site) Check _ t Run)as Eq.
split;[exact Eq|].
intros tab Named i I;specialize(Early tab (eq_trans Eq Named)).
unfold gas_cell;apply Write.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem mark_storage_header (start s t:S)lower packet hp rv bs ws item:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->heap_ptr_at s hp ->valid_heap_mark hp ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n packet+96<=w2n hp ->
storage_cache_header s bs ->live_cache s ws item ->live_cache t ws item ->
(forall tab,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->storage_cache_header t bs.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Seed Old New Early.
destruct(mark_storage_identity start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut Fit Early)as(Key & Keep).
exact(storage_cache_header_keep s t bs ws item Seed Old New Key Keep).
Qed.

Lemma storage_cache_header_high (s:S) bs (buf:word 64):
storage_cache_header s bs ->w2n bs<=w2n buf ->
forall v prev,live_cache s v prev ->forall h ix,heap_ptr_at s h ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len c k,instance_segments ix b len ->instance_segments prev c k ->
w2n buf+64<=w2n c ->segment_apart b len c k.
Proof.
intros(q & Name & Read & Apart) Low v prev Live h ix Ptr Key I b len c k Seg Cache High.
rewrite Name in Key;injection Key as Same.
rewrite Same,(read_reusable_instance s h ix (fresh_instance_is_reusable s h ix I))in Read.
subst ix;exact(Apart v prev Live b len c k Seg Cache ltac:(lia)).
Qed.
End Qz2b90.

Module Qz2b91.
Import Qz268e.
Import Qz1a20.
Import Qz50.
Import Qz1a38.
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
Import Qzd6b Qzc2d Qz1cba Qz268e Qz13e7 Qz13e5 Qzd62 Qz266e Qzdb Qz3 Qz2f5 Qz161 Qzd68 Qz46 Qz2671 Qz17 Qz2b89 Qz19d Qz7e Qz2b8c Qz2b8b Qz1a27 Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz19ae Qz5f4 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2b8e Qz2b77 Qz2692 Qz164a Qz164e Qz1a29 Qz1a3f Qz162.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2b8f Qz2b90 Qz19b1 Qz9f7 Qz2b8b.

Lemma same_storage_frame (s t:S):
state_frame t=state_frame s ->same_storage_index s t.
Proof.
intros Frame;split.
- now change(FLOOKUP(globals(state_frame t))(builder_index_name true)=
FLOOKUP(globals(state_frame s))(builder_index_name true));rewrite Frame.
- intros tab Name i L;exact(f_equal(fun x=>gas_cell x tab i)Frame).
Qed.

(* The packet mark may modify one old cell. The directory is a member of
   the final group, so its live segments avoid that whole packet. *)
Theorem archive_after_mark (last en z mark sys:S) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item h oldOwn previous prior:
indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
account_scan_workspace last bs tx buf arr msg owns X ->
scan_cache_data last ws bs pl msg X item ->
storage_cache_layout last bs ->
state_frame en=state_frame last ->same_storage_index en z ->
state_frame mark=state_frame z ->same_storage_index mark sys ->
top_state z h oldOwn bs tx arr previous prior ->oldOwn packet 96 ->
w2n bs+80<=w2n packet ->
(exists bound,prior_frontier z bs dir bound /\w2n bound<=w2n h /\
forall start,heap_ptr_at en start ->w2n start<=w2n bound) ->
(forall top,heap_ptr_at sys top ->w2n h<=w2n top) ->
memaddrs sys=memaddrs z ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
(forall p,heap_ptr_at last p ->directory_floor sys bs p) /\
exists registry regions hp,heap_ptr_at last hp /\accounts_inv last hp dir registry regions X /\
beacon_archive sys bs pl arr buf item registry regions.
Proof.
intros Loop Work Data Layout E Merge Exit Mark Top Packet Low (bound & Front & LimitH & Age) End Dom Write.
pose proof(same_storage_trans last en sys (same_storage_frame last en E)
(same_storage_trans en z sys Merge(same_storage_trans z mark sys(same_storage_frame z mark Exit)Mark)))as Identity.
assert(Entry:forall p,heap_ptr_at last p ->heap_ptr_at en p).
{ intros p P;change(heap_ptr_at(state_frame en)p);now rewrite E. }
enough(forall p,heap_ptr_at last p ->directory_floor sys bs p) as Floors.
{ split;[exact Floors|].
refine(archive_from_scan last sys bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item
Loop Work Data (same_storage_origin last sys bs Layout Identity) Floors
(fun p t P T=>N.le_trans _ _ _ (N.le_trans _ _ _ (Age p(Entry p P)) LimitH)(End t T))). }
intros p P.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & Ready & (Group & _) & _ & _ & Bounds & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h)as Cap.
refine(directory_floor_from_frontier z sys h oldOwn bs tx arr previous prior dir bound p Top Front
(Age p(Entry p P)) _ Dom _).
- unfold gas_cell;apply Write.
+ rewrite frame_slot_offset by lia;lia.
+ intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- intros r I Slot b len a Seg Cell.
pose proof(proj2(instance_span z h r b len (Ready r I) Seg))as Fit.
pose proof(proj2(Group r(in_or_app _ _ _(or_introl I))) packet 96 b len Packet Seg)as Away.
unfold contained_word in Cell;unfold segment_apart in Away.
apply Write;[lia|]. intros ->;rewrite frame_slot_offset in Cell by lia;lia.
Qed.

Import Qzd68 Qzf0b Qz1158.
(* Keep the scan and the merge in one witness. In particular the
   directory bound belongs to this scan's heap, and the registry
   can be unpacked with its own account and private-list proofs. *)
Definition recorded_beacon_merge (sys:S) bs arr buf item :=
exists (initial last en z finish:S) ret pl rows n bo tx log cell dir floor packet stop msg fence first hp0 outer sources X ws h,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial /\reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)en /\
state_frame en=state_frame last /\evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) /\
indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
account_scan_workspace last bs tx buf arr msg owns X /\scan_cache_data last ws bs pl msg X item /\
storage_iterator_rows last hp0 sources X /\storage_iterator_directory last tx hp0 outer sources /\
stable_source_rows last bs tx sources /\builder_storage_peer_facts last bs bo buf(storage_iterator_segments sources) /\
storage_index_protected last bs tx buf arr /\rows_at_base last bs arr /\transaction_fields_after_record en tx /\
w2n msg+176<=w2n packet /\96<=w2n stop-w2n packet /\w2n bs<=w2n arr+128 /\w2n arr+128<=floor /\
88<=w2n bs /\w2n bs+80<=w2n bo /\w2n bo+72<=dimword 64 /\
88<=w2n(block_key_address bs) /\w2n(block_key_address bs)+24<=w2n arr+128 /\w2n arr+128<=w2n tx /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) /\
(forall bw,gas_cell last bs 32=panSem.Word bw ->root_known_empty last bw) /\
state_frame sys=state_frame finish /\heap_ptr_at z h /\builder_index_origin last finish /\
storage_cache_layout last bs /\scan_headers last msg /\same_storage_index last finish /\
FLOOKUP(globals finish)(strlit "bal_accounts")=Some(ValWord dir) /\
(forall p,heap_ptr_at last p ->directory_floor finish bs p /\ w2n p<=w2n h) /\
(forall top,heap_ptr_at finish top ->w2n h<=w2n top) /\
memaddrs finish=memaddrs z /\be finish=be z /\
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a).

(* Delay the mark facts until the caller can see the write and the index
   height. The old payload is used only to establish cache placement. *)
Definition pending_archive (mark:S) bs arr (packet:word 64) buf :=
forall sys h,heap_ptr_at mark h ->same_storage_index mark sys ->builder_index_origin mark sys ->
FLOOKUP(globals sys)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") ->
(forall top,heap_ptr_at sys top ->w2n h<=w2n top) ->
memaddrs sys=memaddrs mark ->be sys=be mark ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory mark a) ->
forall ws item,live_cache mark ws item ->
(exists pl registry regions,beacon_archive sys bs pl arr buf item registry regions) /\
recorded_beacon_merge sys bs arr buf item.

Definition current_archive (sys:S) bs arr buf :=
forall ws item,live_cache sys ws item ->
(exists pl registry regions,beacon_archive sys bs pl arr buf item registry regions) /\
recorded_beacon_merge sys bs arr buf item.

Definition archived_header (keys sys:S) bs arr :=
storage_cache_header sys bs /\
forall buf,FLOOKUP(globals keys)builder_key=Some(ValWord buf) ->
current_archive sys bs arr buf.

Lemma current_archive_same (s t:S) bs arr buf:
state_frame t=state_frame s ->current_archive s bs arr buf ->current_archive t bs arr buf.
Proof.
intros Frame Old ws item Live.
assert(L:live_cache s ws item)by(change(live_cache(state_frame t)ws item)in Live;now rewrite Frame in Live).
destruct(Old ws item L)as(Weak & Trace).
split.
2:{ destruct Trace as(initial & last & en & z & finish & ret & pl0 & rows & n & bo & tx & log & cell & dir & floor & packet & stop & msg & fence & first & hp0 & outer & sources & X & world & h & Facts).
exists initial,last,en,z,finish,ret,pl0,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,world,h.
cbv zeta in Facts |- *.
now rewrite Frame. }
destruct Weak as(pl & registry & regions & last & origin & hp & packet & X & w & msg &
Group & Data & Prefix & Buffer & Covered & Back & Floor & Grow).
exists pl,registry,regions,last,origin,hp,packet,X,w,msg.
refine(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj
(storage_index_origin_trans last s t Back(storage_index_origin_frame s t Frame))(conj _ _))))))).
- change(directory_floor(state_frame t)bs hp);now rewrite Frame.
- intros h H;apply Grow;change(heap_ptr_at(state_frame t)h)in H;now rewrite Frame in H.
Qed.

Lemma archived_header_frame (s t u v:S) bs arr:
state_frame t=state_frame s ->FLOOKUP(globals v)builder_key=FLOOKUP(globals u)builder_key ->
archived_header u s bs arr ->archived_header v t bs arr.
Proof.
intros F K (Header & A);split;[exact(storage_cache_header_frame s t bs F Header)|].
intros buf Name;rewrite K in Name;exact(current_archive_same s t bs arr buf F (A buf Name)).
Qed.
End Qz2b91.

Module Qz2b92.
Import Qz2b7d.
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
Import Qzc2d Qz13e7 Qz13e5 Qzdb Qz3 Qz2f5 Qz1 Qz46 Qz1ad Qz17 Qz19b1 Qz60f Qz7e Qz50 Qz2b8d Qz5 Qz67b Qz9fd Qz1d Qz1654 Qz29e4 Qz5f4 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition packet_registry (s:S) (bs arr packet:word 64) (extra:word 64->N->Prop) :=
exists z h rows peers oldOwn oldTx,state_frame s=state_frame z /\
top_state z h oldOwn bs oldTx arr rows peers /\
oldOwn (n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96 /\
(forall b k,extra b k ->oldOwn b k) /\
merge_target_floor z bs arr /\(forall later:word 64,w2n h<=w2n later ->prior_block_inners z h bs later rows peers).
End Qz2b92.

Module Qz2b93.
Import Qz2b7d.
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
Import Qz1cba Qz21b1 Qz25eb Qz1f39 Qzdb Qz1 Qz1ad Qz17 Qz19b1 Qz60f Qz7e Qz50 Qz2b8d Qz2b92 Qz5 Qz9fd Qz1d Qz5f4 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition upper_cache (bs:word 64) item b len:=
instance_segments item b len /\w2n bs<w2n b+len.

Definition packet_cache_registry (s:S) bs arr packet:=
exists ws item,live_cache s ws item /\packet_registry s bs arr packet (upper_cache bs item).




Lemma packet_cache_from_merge (s z:S) h rows peers oldOwn oldTx ws item bs pl arr msg packet:
state_frame s=state_frame z ->live_cache s ws item ->cache_locations pl bs msg item ->
top_state z h oldOwn bs oldTx arr rows peers ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->oldOwn packet 96 ->
(forall b k,scan_high_arrays msg item b k ->oldOwn b k) ->
(merge_target_floor z bs arr /\(forall later:word 64,w2n h<=w2n later ->prior_block_inners z h bs later rows peers)) ->
packet_cache_registry s bs arr packet.
Proof.
intros Frame Live Loc Top Prefix Packet More Prior.
exists ws,item;split;[exact Live|].
exists z,h,rows,peers,oldOwn,oldTx.
refine(conj Frame(conj Top(conj Prefix(conj Packet(conj _ Prior))))).
intros b k (Seg & High);apply More;split;[exact Seg|].
destruct(Loc b k Seg)as[(_ & Small)|L];[lia|exact L].
Qed.
End Qz2b93.

Module Qz2b94.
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
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.



Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz1758 Qz11fa.
Import Qzd78.
Import Qz174e Qz14bf Qz14e6 Qz14b8 Qz1429 Qz1550 Qz1750.
Import Qz67d Qz186 Qz1428 Qz63c Qz14bd Qz655 Qz67e.
Import Qz680 Qz1430 Qz10a8 Qz2b66 Qz14e7 Qz2b8a Qz1cba.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma index_with_history_region {F}(s:state 64 F)hp tab size stride parts (records:word 64->Prop) b len:
(forall p n,directory_table_piece s hp tab size stride parts p n ->segment_apart p n b len) ->
builder_index s hp tab size stride parts(fun _ p=>records p) ->
builder_index s hp tab size stride (protect_early_region parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->gas_cell s tab 80=Word(n2w cap) ->
separated_segments parts tab stride ks ns ord cap ->separated_segments (protect_early_region parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n [Q|(-> & ->)];[exact(Apart q n Q)|].
assert(Sep:forall c k,table_segment tab ks ns ord cap stride c k ->segment_apart b len c k).
{ intros c k S;destruct(Ceiling c k (ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap
(conj Layout(conj End(conj Min(conj Installed(conj Apart S)))))))))))as[L|R];[now right|now left]. }
unfold table_outside_segment;repeat split;apply Sep;unfold table_segment;auto 6. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto))) Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _ (proj1(proj1 Ready)) End ltac:(lia)(proj2(proj2(proj1 Ready) 80(n2w(2*half))ltac:(auto))) Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x (or_introl Q) Cell).
Qed.


(* A zone may over-approximate its vector. Retain the subintervals
   outside the cache, using only the actual header and buffer to show
   the resident vector still fits. *)
Definition history_zones (zones:list_zones) p len :list_zones:=
fun ad k b n=>covers_list_region (zones ad k) b n /\segment_apart b n p len.

Definition history_buffers {F}(s:state 64 F) hp dir p len:=
forall ad k l data count cap,necessary_record s hp dir ad ->
gas_cell s ad(account_list_offset k)=Word l ->vector_words s l data count cap ->
w2n data+cap*account_list_width k<=w2n heap_limit ->
segment_apart data (cap*account_list_width k) p len.

Lemma history_interval_catalog (s:state 64 HostMemory.HostMemory) hp dir parts records zones p len ws item:
catalog_directory s hp dir parts records zones ->
cache_read_layout s dir ->live_cache s ws item ->instance_segments item p len ->
history_buffers s hp dir p len ->
88<=w2n p ->24<=len ->w2n p+len<=w2n hp ->
let more:=protect_early_region parts p len in
let rs:=necessary_record s hp dir in
let zs:=history_zones zones p len in
catalog_directory s hp dir more rs zs /\catalog_protected_region more rs zs p len /\
forall c k,catalog_protected_region parts records zones c k ->catalog_protected_region more rs zs c k.
Proof.
intros D (top & ps & vs & us & ix & Dir & _ & _ & Gap) Live Seg Buff Low Size End more rs zs.
assert(top=hp)by(pose proof(proj1 D)as H;pose proof(proj1 Dir)as T;unfold heap_ptr_at in H,T;rewrite H in T;now injection T).
subst top.
assert(Away:forall c k,directory_read_piece s hp dir parts rs zones c k ->segment_apart c k p len).
{ intros c k J;exact(Gap ws item Live c k (or_introl(necessary_piece _ _ _ _ _ _ _ _ _ _ Dir J)) p len Seg). }
destruct(minimize_directory _ _ _ _ _ _ D)as(H & Name & Base & Bounds & Index & Lists).
split.
- refine(conj H(conj Name(conj Base(conj _ (conj _ _))))).
+ intros c k [J|(-> & ->)];[exact(Bounds c k J)|lia].
+ exact(index_with_history_region s hp dir 20 24 parts rs p len (fun c k J=>Away c k(or_introl J))Index).
+ destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
* intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Hd & Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|apply Away;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*account_list_width k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
* intros ad A;destruct(Rc ad A)as(c & n & J & B);exists c,n;split;[now left|exact B].
* intros ad k c n A ((b & m & J & L & U) & _).
destruct(Cov ad k b m A J)as(q & r & Old & Q & R);exists q,r;split;[now left|lia].
* intros ad peer k c n A B ((b & m & J & L & U) & _).
specialize(Sep ad peer k b m A B J);unfold segment_apart in *;lia.
* intros ad peer k j A B Diff c n q r ((b & m & J & L & U) & _) ((v & t & V & X & Y) & _).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold segment_apart in *;lia.
* intros ad k c n A ((b & m & J & L & U) & _);specialize(Fit ad k b m A J);lia.
- split.
+ split;[exists p,len;split;[right;auto|lia]|split].
* intros ad A;apply Away;right;left;auto.
* intros ad k c n A (_ & Clear);exact Clear.
+ intros c n ((b & m & J & L & U) & Ad & Zone);split;[exists b,m;split;[now left|lia]|split].
* intros ad A;exact(Ad ad (A _ _ _ D)).
* intros ad k q r A ((v & t & V & X & Y) & _).
specialize(Zone ad k v t (A _ _ _ D) V);unfold segment_apart in *;lia.
Qed.
End Qz2b94.

Module Qz2b95.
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
Import Qz14be Qz14e7 Qz67b Qz162 Qz2b94 Qz2b66 Qz14e8 Qz17 Qz10a8 Qz4b Qz1431 Qz5 Qz1430.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A catalog can reserve unused space. Keep a witness whose live zones
   avoid this cache segment, independently of other catalog witnesses. *)
Definition history_zone_gap {F}(s:state 64 F) dir p len:=
exists hp ps rs zs,catalog_directory s hp dir ps rs zs /\
forall ad k b n,rs ad ->zs ad k b n ->segment_apart b n p len.

Lemma history_zone_step {F}(s t:state 64 F) dir p len hp top parts records zones:
history_zone_gap s dir p len ->catalog_directory s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,directory_read_piece s hp dir parts records zones b n ->
forall a,contained_word b n a ->memory t a=memory s a) ->
history_zone_gap t dir p len.
Proof.
intros(h & ps & rs & zs & D & Gap) Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold heap_ptr_at in P,Q;rewrite Q in P;injection P as <-.
exists top,ps,(necessary_record s hp dir),zs;split.
- refine(catalog_directory_piece_frame s t hp top dir ps ps _ zs
(minimize_directory s hp dir ps rs zs D) M Dom Byte H G (or_introl eq_refl) Tab _).
intros b n R;exact(Keep b n (necessary_piece s hp dir ps parts records zs zones b n Dir R)).
- intros ad k b n A;exact(Gap ad k b n (A _ _ _ D)).
Qed.

Lemma history_zone_buffers {F}(s:state 64 F) dir p len:
history_zone_gap s dir p len ->forall h,heap_ptr_at s h ->history_buffers s h dir p len.
Proof.
intros(hp & ps & rs & zs & D & Gap) h H ad k l data count cap A Slot (Base & _ & Size) End.
pose proof(proj1 D)as P;unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-.
pose proof(A _ _ _ D)as R.
destruct D as(_ & _ & _ & _ & _ & [Lists _ _ _ _ _]).
destruct(Lists ad R k)as(q & d & m & c & S & (B & _ & C) & _ & _ & Width & _ & _ & Bound & _ & b & n & Z & Low & High).
rewrite Slot in S;injection S as <-.
rewrite Base in B;injection B as <-.
rewrite Size in C;injection C as E.
assert(c=cap).
{ pose proof(w2n_lt heap_limit);rewrite !N.mod_small in E by nia;lia. }
subst c;specialize(Gap ad k b n R Z);unfold segment_apart in *;lia.
Qed.
End Qz2b95.

Module Qz2b96.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.

Import Qz2b8a Qz2b95 Qz2b94 Qz2b66 Qz14e8 Qz17 Qz21b1.

(* One catalog for the entire table. This lets a growth step compare
   each vector with all old segments before updating the cache. *)
Definition cache_zone_layout (s:S) dir:=
exists hp ps rs zs,catalog_directory s hp dir ps rs zs /\
forall w q,live_cache s w q ->forall c k,instance_segments q c k ->
forall ad j b n,rs ad ->zs ad j b n ->segment_apart b n c k.

Lemma cache_zone_buffers (s:S) dir ws item:
cache_zone_layout s dir ->live_cache s ws item ->
forall p k,instance_segments item p k ->forall h,heap_ptr_at s h ->history_buffers s h dir p k.
Proof.
intros(hp & ps & rs & zs & D & Gap) Live p k Seg.
apply history_zone_buffers;exists hp,ps,rs,zs;exact(conj D(Gap ws item Live p k Seg)).
Qed.

Theorem scan_zone_layout (mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
cache_zone_layout s dir.
Proof.
intros (_ & ws & item & W & Data & Peer & _ & _ & hp & parts & records & zones & old & fresh & index &
H & Dir & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _ & _ & _ & Floor & _ & _ &
(_ & _ & Protect) & _) Keys Low Above.
exists hp,parts,records,zones;split;[exact Dir|].
intros w q Live c k Seg ad j b bytes R Z.
pose proof(scan_item_identity s ws bs pl msg X item (eq_trans Keys W) Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High].
- right;pose proof(proj2(proj2 Floor)ad j b bytes R Z);lia.
- exact(proj2(proj2(Protect c k (conj Seg High)))ad j b bytes R Z).
Qed.

Lemma zone_layout_same (s t:S) dir:
state_frame t=state_frame s ->cache_zone_layout s dir ->cache_zone_layout t dir.
Proof.
intros E (h & ps & rs & zs & Dir & Gap).
exists h,ps,rs,zs;split;[exact(catalog_directory_same_frame s t h dir ps rs zs E Dir)|].
intros w q Live;apply(Gap w q);change(live_cache(state_frame s)w q);now rewrite <-E.
Qed.

Lemma zone_layout_step (s t:S) dir hp top parts records zones ws item:
cache_zone_layout s dir ->live_cache s ws item ->live_cache t ws item ->
catalog_directory s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,directory_read_piece s hp dir parts records zones b n ->
forall a,contained_word b n a ->memory t a=memory s a) ->
cache_zone_layout t dir.
Proof.
intros(h & ps & rs & zs & D & Gap) Before After Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold heap_ptr_at in P,Q;rewrite Q in P;injection P as <-.
exists top,ps,(necessary_record s hp dir),zs;split.
- refine(catalog_directory_piece_frame s t hp top dir ps ps _ zs
(minimize_directory s hp dir ps rs zs D) M Dom Byte H G (or_introl eq_refl) Tab _).
intros b n R;exact(Keep b n (necessary_piece s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Gap ws item Before c k Seg ad j b n (A _ _ _ D)).
Qed.
End Qz2b96.

Module Qz2b97.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.

Import Qz2b8a Qz2b95 Qz2b94 Qz2b66 Qz14e8 Qz17 Qz21b1.

Import Qz2b96 Qz50.
Definition builder_cache_layout (s:S) dir:=cache_read_layout s dir /\cache_zone_layout s dir.

Lemma builder_layout_same (s t:S) dir:
state_frame t=state_frame s ->builder_cache_layout s dir ->builder_cache_layout t dir.
Proof.
intros E (L & Z);exact(conj(layout_same s t dir E L)(zone_layout_same s t dir E Z)).
Qed.
Definition cache_buffer_order (bs buf:word 64) item :=
forall p k,instance_segments item p k ->
w2n p+k<=w2n bs \/w2n buf+64<=w2n p.

Lemma scan_buffer_order (s:S) ws bs pl msg X item buf:
w2n buf+64<=w2n msg+176 ->scan_cache_data s ws bs pl msg X item ->
cache_buffer_order bs buf item.
Proof.
intros Low (_ & _ & _ & _ & _ & _ & Loc & _) p k Seg.
destruct(Loc p k Seg)as[(_ & Small)|High];[now left|right;lia].
Qed.
End Qz2b97.

Module Qz2b98.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzd6b Qz1551 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.


Import Qz18a7 Qz1757 Qz1552 Qzf0b Qz1550 Qz162.
Import Qzdea Qz14e3 Qz18a3 Qzd6c Qz9fd Qz18a8 Qz13e7.
Import Qz175c Qz1759 Qz14d5 Qz18a9.
Import Qz19e2 Qz19b6 Qz164a Qz164e.
Import Qzd5f Qz1a27 Qz1a25.
Import Qz2b65 Qz26f2 Qz25eb Qz2692 Qz179f Qz2673 Qz14f3.
Lemma indexed_protected_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X (extra:word 64->N->Prop):
state_frame t=state_frame s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (fun h a b c=>indexed_storage_scan_ownership X s dir packet h a b c /\forall p k,extra p k ->catalog_protected_region a b c p k) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (fun h a b c=>indexed_storage_scan_ownership X t dir packet h a b c /\forall p k,extra p k ->catalog_protected_region a b c p k).
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & ((origin & registry & regions & Before & Accounts & Private) & ix & Named & Width60 & Live & Guard) & Protected) & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
assert(After:indexed_storage_scan_ownership X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(xinv_frame X origin s t hp registry regions packet Frame Before)|split;[change(accounts_inv(state_frame t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(instance_ready(state_frame t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ catalog_warm_rows _ _ _ _ _ _) /\ _ => split;[|exact(conj After Protected)] end.
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.




Lemma protected_frame {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
state_frame t=state_frame s ->
protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros E (L & w & item & W & Data & Peer & Rt & Reg).
split;[exact L|exists w,item;split;[exact W|split;[exact(scan_data_frame s t w bs pl msg X item L E Data)|]]].
split.
- intros p k High;destruct(Peer p k High)as(A & B);split.
+ intros q l J;apply(A q l);change(scan_live_regions(state_frame t)sources q l)in J;rewrite E in J;exact J.
+ intros h ix Pt Name R.
change(heap_ptr_at(state_frame t)h)in Pt.
change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address ix)))in Name.
change(instance_ready(state_frame t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(runtime_tables_frame s t bs tx msg fence first _ E Rt)|].
exact(indexed_protected_frame s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X
(scan_high_arrays msg item) E Reg).
Qed.
End Qz2b98.

Module Qz2b99.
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
Import Qzd6b Qz164f Qz66d Qz13e7 Qzd62 Qz146a Qz14f3 Qz14d5 Qzdb Qz3 Qz2f5 Qz1 Qzd68 Qz18b4 Qz19bb Qz1a38 Qz15ce Qz2a5f Qz2a60 Qz17 Qz2ff Qz67e Qz7e Qz19b9 Qz1a27 Qz19b6 Qz19d3 Qz1667 Qz1a3 Qz1967 Qz67b Qz9fd Qz1d Qz19e1 Qz2a5a Qz2a5e Qz6b0 Qz162 Qzd66 Qz1653 Qz4b.
Import alignment.
Import panLang.
Open Scope N_scope.

(* Each storage writer transports the protected ranges on its own
   catalog witness. Only insertion may grow the directory. *)
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation remove_body := (function_body guestFn_remove_storage_write).
Theorem protected_storage_add_preserves_ownership {F}(initial s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X (extra:word 64->N->Prop) (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun h a b c=>indexed_storage_scan_ownership X u dir packet h a b c /\
forall p l,extra p l ->catalog_protected_region a b c p l) in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial add_body s ->
(forall h,heap_ptr_at s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Tables s ->named_storage_index_covered s X ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
owned_query 20 X key ->owned_query 32 X slot ->
(exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key) ->

evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
(forall h p,heap_ptr_at s h ->heap_ptr_at t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) /\
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Base At Bound EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape (Fit & Q) (_ & Qs) KeyOwned Run.
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _) & _) & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.

destruct(xgroup_add_storage_any X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)
as(top & rows' & R' & Grow & _ & _ & After & _).
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n top<=w2n heap_limit)by lia.
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0111.Qz2a5f.add_keys as All;apply List.forallb_forall with(x:=k) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (add_body,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0111.Qz2a5f.storage_add_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split.
{ intros a b A B;unfold heap_ptr_at in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as <-;injection B as <-;lia. }
split;[intros [];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(registered_scan_transports_witness s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _ (fun ix=>Ic hp ix H) Names D Byte Words).
intros parts records zones old fresh (((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) & Protect) Dir B T Group Sep.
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
exists more,rs,zs;split;[exact Step|split;[exact End|split;[split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(writer_preserves_catalog_instance s t hp top parts records zones more rs zs st X CI (Coverage hp st H Named(proj1 CI)) Step (proj1 Span) D Byte Words)]]]|]]].
intros p l J;exact(catalog_protected_region_after_growth _ _ _ _ _ _ _ _ _ (Protect p l J)(Bound hp H p l J)Step).
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover (fun ix=>Ic hp ix H) Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
Theorem protected_storage_remove_preserves_ownership {F}(initial scan s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X (extra:word 64->N->Prop) (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun h a b c=>indexed_storage_scan_ownership X u dir packet h a b c /\
forall p l,extra p l ->catalog_protected_region a b c p l) in
mapped initial ->reached Qz1d.entry_call initial storage_outer_tail scan ->reached storage_outer_tail scan remove_body s ->
(forall h,heap_ptr_at s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Tables s ->named_storage_index_covered s X ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
evaluate(remove_body,s)=(Some(panSem.Return ret),t) ->
(forall h p,heap_ptr_at s h ->heap_ptr_at t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) /\
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Root At Bound EntryTables Coverage Stable Cover Ic Wc Run.
destruct(remove_entry_caller initial scan s(proj1 M)Root At)as(caller & key & slot & idx & _ & _ & _ & Ad & Sl & Id & _).
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _) & _) & _).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Ms.

destruct(xgroup_remove_with_accounts X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After & _).
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n hp<=w2n heap_limit)by lia.
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0111.Qz2a60.removal_keys as All;apply List.forallb_forall with(x:=k) in All;[|cbn [List.In] in In |- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (remove_body,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0111.Qz2a60.storage_remove_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split.
{ intros a b A B;unfold heap_ptr_at in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as <-;injection B as <-;lia. }
split;[intros [];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(registered_scan_transports_witness s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _ (fun ix=>Ic hp ix H) Names D Byte Words).
intros parts records zones old fresh (((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) & Protect) Dir B T Group Sep.
destruct(private_storage_remove_directory X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id (Names (strlit "bal_accounts") ltac:(cbn;tauto)) Run)as(End & Live & Owner).
exists parts,records,zones;split;[apply directory_growth_refl|split;[exact End|split;[split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(writer_preserves_catalog_instance s t hp hp parts records zones parts records zones st X CI (Coverage hp st H Named(proj1 CI)) (directory_growth_refl _ _ _ _) (N.le_refl _) D Byte Words)]]]|exact Protect]]].
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover (fun ix=>Ic hp ix H) Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End Qz2b99.

Module Qz2b9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2b65 Qz2640 Qz1758 Qz1a0e Qz1444 Qz1a11 Qz1654 Qz1a38 Qzd6c Qz211a.

Lemma runtime_reserve_kept {F}(s t:state 64 F)bs tx msg fence first buf arr owns X extra:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first extra ->
account_scan_workspace s bs tx buf arr msg owns X ->
(forall h p,heap_ptr_at s h ->heap_ptr_at t p ->w2n h<=w2n p) ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
runtime_tables_owning t bs tx msg fence first extra.
Proof.
intros R T Ex (_ & _ & _ & _ & Cover) Grow D B Keep.
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct T as(p & _ & _ & _ & P & A & Cap & _ & _ & _ & _ & _ & Bt & Tt & _).
pose proof(runtime_combine s bs tx msg fence first owns (fun _ _=>False) extra
(runtime_subset s bs tx msg fence first (fun p k=>owns p k \/False) _ R ltac:(intros u k [J|[]];exact J)) Ex)as Joint.
destruct(runtime_group_snapshot s bs tx msg fence first h _ Joint H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
refine(runtime_subset t bs tx msg fence first extra _ (Recover t p P A (conj(Grow _ _ H P)Cap)
(eq_trans Bt(eq_sym Bs))(eq_trans Tt(eq_sym Ts))D B _) (fun _ _ J=>or_intror(or_intror J))).
intros a C.
assert(G:reusable_instance_group s h owns(List.app(List.app os fs)ws)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd & Sep).
split;[exact Rd|intros u k b n J;exact(Sep u k b n(or_introl J))]. }
destruct(Cover h os fs ws H Bl Tr Warm G a C)as(b & l & J & Within);exact(Keep b l a J Within).
Qed.

Lemma protected_writer {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reg:=fun u extra=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
(forall h p,heap_ptr_at s h ->heap_ptr_at t p ->w2n h<=w2n p) ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
(forall extra:word 64->N->Prop,(forall h,heap_ptr_at s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s (fun h a b c=>indexed_storage_scan_ownership X s dir packet h a b c /\
forall p k,extra p k ->catalog_protected_region a b c p k) ->
Reg t (fun h a b c=>indexed_storage_scan_ownership X t dir packet h a b c /\
forall p k,extra p k ->catalog_protected_region a b c p k)) ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Reg (L & w & item & W & Data & Peer & Rt & C) (Initial & Cov & _) Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,heap_ptr_at s h ->forall p l,scan_high_arrays msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
split;[exact L|exists w,item;split;[exact W|split]].
- exact(scan_data_writer s t w bs pl msg tx buf arr owns X item Order L D B Keep Work Data).
- split;[|exact(conj(runtime_reserve_kept s t bs tx msg fence first buf arr owns X _ (proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_ & hp & parts & records & zones & old & fresh & ix & H & _ & _ & _ & _ & _ & _ & Nm & _ & _ & Ready & _ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & _ & Rst & _) & _).
intros p k High;destruct(Peer p k High)as(Away & Accounts);split.
+ intros q l [I|(top & r & P & N0 & R & S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(unchanged_row_header_identity s t hp top st r(fresh_instance_is_reusable s hp st Rst)(fresh_instance_is_reusable t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) J)]).
subst r;apply Away;right;exists hp,st;auto.
+ intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_ & _ & _ & Index & _).
assert(r=ix)by(apply(unchanged_row_header_identity s t hp top ix r(fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _ (or_introl(conj eq_refl eq_refl))) J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End Qz2b9a.

Module Qz2b9b.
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
Import Qzd6b Qz25eb Qz2b65 Qz2b9a Qz13e7 Qzd62 Qz14f3 Qzd68 Qz1a3f Qz1a27 Qz19b6 Qz1a11 Qz1654 Qz162.
Open Scope N_scope.

Definition protected_effect {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=
forall mid sources,
protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.

Lemma apply_protected_effect {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reg:=fun u (extra:word 64->N->Prop)=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h a b c=>indexed_storage_scan_ownership X u dir packet h a b c /\
forall p k,extra p k ->catalog_protected_region a b c p k) in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
(forall extra:word 64->N->Prop,(forall h,heap_ptr_at s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s extra ->
(forall h p,heap_ptr_at s h ->heap_ptr_at t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) /\
Reg t extra) ->
protected_effect s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources Payload.
pose proof Payload as(_ & ws & item & _ & _ & _ & Rt & C).
assert(Bounds:forall h,heap_ptr_at s h ->forall p l,scan_high_arrays msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow & Name & _).
exact(protected_writer mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources
Payload Loop Work Order Grow D B Kept Name (fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End Qz2b9b.

Module Qz2b9c.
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
Import Qzd6b Qz2b99 Qz2b9b Qz13e7 Qzd62 Qz9dc Qz1650 Qz146a Qzdb Qz3 Qz2f5 Qz1 Qzd68 Qz18b4 Qz19bb Qz19b5 Qz15ce Qz2a5f Qz2a60 Qz2a61 Qz1a3f Qz2658 Qz17 Qz67e Qz19d Qz7e Qz50 Qz65a Qz1667 Qz1a3 Qz5 Qz1d Qz1a11 Qz1651 Qz1660 Qz1654 Qz2a62 Qz26b9 Qz2a64 Qz2a63 Qz26b7 Qz2a65 Qz1469.
Import alignment.
Import panLang.
Open Scope N_scope.

Theorem returning_protected_tail_at_items {F}(initial scan last baseline:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv (Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\Carry X u) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
(forall X u v,state_frame v=state_frame u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->owns_kept X u v ->Tables X u ->Tables X v ->account_scan_workspace u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->protected_effect u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial storage_outer_tail scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
(forall inner x s X key slot,reached storage_outer_tail scan builder_storage_scan inner ->Inv inner ->
reached builder_storage_scan inner storage_scan_body x ->Inv x ->reached storage_scan_body x (function_body guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->account_scan_workspace s bs tx buf arr msg owns X ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->
owned_query 32 X slot) ->
(forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached storage_outer_tail scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,has_word s(strlit "addr")a ->indexed_transaction_address s tx a) ->Inv t) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Ts & Work & Extra) & Sep) & Obs & Snap);split;[split|].
- exists X;split;[exact(indexed_storage_loop_frame u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(account_workspace_frame u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(index_separation_same_frame u v msg E Sep).
- exact(conj(scan_observations_trans baseline u v tx wanted Obs(scan_observations_same_frame u v tx wanted E))(storage_outer_snapshot_frame scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,state_frame(state_frame u)=state_frame u)by(intros [];reflexivity).
pose proof AtStart as(((X0 & T0 & _) & _) & _).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached storage_outer_tail scan builder_storage_scan inner ->Inv(state_frame inner) ->
normal_frame builder_storage_scan inner Inv builder_storage_scan).
{ intros inner Inner StartInner.
destruct(Frames (state_frame inner) inner (eq_sym(Id inner))StartInner)as(_ & _ & SInner).
destruct(started_storage_inner_address initial scan inner bs tx msg fence first owns (proj1 M) Root Inner Runtime SInner)as(selected & Field & SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(storage_scan_item_frame inner Inv (path_code _ _ (proj1 M) _ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _ (Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames (state_frame s) s(eq_sym(Id s))Pin)as Live.
unfold listed_builder_call,builder_storage_changes in Allow;cbn[existsb]in Allow.
pose proof Live as(((X & Ts & Work & Extra) & Sep) & Obs & Snap).
pose proof(storage_outer_key_between scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qz1660.storage_index_caller_checked as(_ & _ & _ & _ & _ & Decl).
rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(inner_storage_index_caller_address initial inner s a (proj1 M) InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as <-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qz1651.add_decl as(ps & sh & Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(add_entry_caller initial scan s(proj1 M)Root R)as(caller & key & slot & idx & nv & _ & _ & _ & A & K & I & V & Shape & _).
pose proof(Keys inner x s X key slot Inner (Frames _ inner(eq_sym(Id inner))StartInner) Item (Frames _ x(eq_sym(Id x))InvX) InItem Live Ts Extra Work A K)as Qs.
pose proof(inner_add_entry_caller_address initial inner s key (proj1 M) InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as <-.
rename selected into key;destruct CurrentKey as(outer & SlotField & Indexed).
pose proof(indexed_storage_workspace_query s bs tx buf arr msg fence first owns X key outer (proj1(proj1 Ts)) Work SlotField Indexed)as Q.
assert(O:exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key)by(exists outer;auto).
destruct(indexed_storage_workspace_add initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R) Ts Sep Work Order A K I V Shape Q Qs O E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0111.Qz2a5f.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root R)) AtTrue _ _ E)as Name.
assert(Effect:protected_effect s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(apply_protected_effect s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(protected_storage_add_preserves_ownership initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more (fun _=>False) M Base(reached_trans _ _ _ _ _ _ Root R)
Bound Reg (proj1(proj2 Ts)) Sep Cover (fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction) A K I V Shape Q Qs O E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(scan_observations_trans baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps & sh & Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(indexed_storage_workspace_remove initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0111.Qz2a60.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root R)) AtTrue _ _ E)as Name.
assert(Effect:protected_effect s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(apply_protected_effect s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(protected_storage_remove_preserves_ownership initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more (fun _=>False) M Root R
Bound Reg (proj1(proj2 Ts)) Sep Cover (fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction) E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(scan_observations_trans baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))]. }
apply(Frames (state_frame last)last(eq_sym(Id last))).
exact(storage_outer_frame_from_scans initial scan Inv (proj1 M) Root Calls scan last _ (reached_root _ _) Run Logic.I (Frames scan _ (Id scan)AtStart)).
Qed.
End Qz2b9c.

Module Qz2b9d.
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
Import Qzd6b Qz6b5 Qz2a54 Qzd62 Qz266e Qz146a Qzdb Qz1 Qzd68 Qz46 Qz1158 Qz18b4 Qz19bb Qz2a55 Qz2a68 Qz1a3f Qz2658 Qz11fa Qz17 Qz7e Qzefa Qz1967 Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz1a11 Qz2a67 Qz1654 Qz26ba Qz211a Qz26b7 Qz6b0 Qz162 Qzd66 Qze55 Qze1d.
Import Qz1a40.
Open Scope N_scope.

Import alignment.
Import panLang.

Lemma kept_runtime_index {F}(s t:state 64 F)bs tx msg fence first owns X:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->owns_kept X s t ->
memaddrs t=memaddrs s ->be t=be s ->linked_block_index s bs ->linked_block_index t bs.
Proof.
intros (hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & Block & Tx & Warm & Group & _)
(top & os2 & fs2 & ws2 & Top & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block2 & _ & _ & Group2 & _)
Cover Keep Dom Byte R.
assert(Frame:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Tx Warm Group a C)as(p & k & A & S);exact(Keep p k a A S). }
destruct R as(h & item & P0 & (D & Cell) & R & W).
unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block In)as(pre & q & post & ListEq & Sq & _).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready & Apart).
assert(E:item=q).
{ apply(reusable_address_unique s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
assert(Slot:gas_cell t bs 72=Word(table_address q)).
{ unfold gas_cell;rewrite Frame;[exact Cell|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rt:truncate_row t hp q).
{ apply(truncate_row_segments s t hp q R Dom Byte).
intros b len x Seg C;apply Frame;right;right;right;exists q,b,len;auto. }
destruct(row_binding_member t bs _ _ _ Block2 In)as(xs & q2 & ys & Eq & (_ & V) & _).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group2 q2 J))as Ready2.
assert(q=q2)by(apply(reusable_address_unique t hp top q q2 (proj1 Rt)Ready2);cbn[account_index_table record_offset]in V;congruence).
subst q2;exists top,q;split;[exact Top|split;[split;[now rewrite Dom|exact Slot]|exact(conj(conj Ready2(proj2 Rt))W)]].
Qed.
End Qz2b9d.

Module Qz2b9e.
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
Import Qzd6b Qz26f8 Qz268e Qz2b98 Qz2b65 Qz2b9c Qz2a54 Qzd62 Qz266e Qz146a Qz3 Qz1 Qzd68 Qz46 Qz2a74 Qz18b4 Qz19bb Qz2a55 Qz1a3f Qz2658 Qz17 Qz19a2 Qz2a76 Qz7e Qz19b6 Qz5 Qz67b Qz1d Qz2a8d Qz9ec Qz1a11 Qz2a67 Qz1a40 Qz26ba Qz211a Qz26b7 Qz2a79 Qz19ae.
Import alignment.
Import panLang.
Open Scope N_scope.

Import Qz2b9d Qz1158.
Theorem returning_protected_stable_tail(initial scan last baseline bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv hp outer sources(wlo:N):
let Carry:=fun X u=>storage_iterator_rows u hp sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\stable_source_rows u bs tx sources /\(message_warm_order scan msg ->scan_headers u msg) /\protected_payload scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a)) in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\Carry X u) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial storage_outer_tail scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp outer sources ->88<=w2n(block_key_address bs) ->w2n bo+88<=w2n arr ->
(forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached storage_outer_tail scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,has_word s(strlit "addr")a ->indexed_transaction_address s tx a) ->Inv t) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(returning_protected_tail_at_items initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R & P & St & Hdr & Payload & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(storage_iterator_rows_frame u v hp sources X E R)|split;[exact(builder_storage_peer_frame u v bs bo buf _ E P)|split;[exact(stable_source_frame u v bs tx sources E St)|]]].
split;[intro Seed;exact(scan_headers_frame u v msg E(Hdr Seed))|split;[exact(protected_frame scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources E Payload)|split;[intro I;exact(block_index_frame u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(storage_index_protected_frame u v bs tx buf arr E Q)|split;[exact(represented_rows_frame u v bs _ E Rw)|split]].
+ intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R & P & St & Hdr & Payload & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(storage_iterator_rows_kept u v hp sources X R D B W)|split].
+ refine(indexed_storage_peers_after_writer u v bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns X _ (proj1 Tu)(proj1 Tv) Work Order Floor Low Before Fit (proj1(proj2 Tu)) _ P W Name).
intros b len (row & Member & Width & Seg);exact(proj2(R row Member Width)b len Seg).
+ split;[exact(stable_source_writer u v bs tx msg fence first owns X sources (proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work)))) D B W St)|].
split;[intro Seed;exact(scan_headers_kept u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Effect scan sources Payload)|]].
split;[intro I;exact(kept_runtime_index u v bs tx msg fence first owns X (proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work)))) W D B (Link I))|].
split;[|intros a Ca;rewrite(owns_kept_tx72 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(storage_index_protected_step u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_ & _ & Prefix & _ & _).
split;[exact(owns_kept_rows u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
* intros y G Ly Ky;unfold contained_word in G.
rewrite(W _ _ y Prefix ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold contained_word;lia) Ly Ky).
* intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _ (bo+n2w off)%w Prefix ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0 & T0 & _) & _) & _).
destruct Ii as(_ & _ & Snapshot).
destruct Ix as(((Xi & Ti & Wi & RowsI & _) & _) & _).
apply(directory_iteration_slot_owned initial scan inner x en bs tx msg fence first owns hp outer sources X slot (proj1 M) Root Inner Item At Sl (proj1(proj1 T0)) Dir Snapshot).
+ intros row In Width Local;exact(proj1(RowsI row In Width)).
+ intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part) W).
Qed.
End Qz2b9e.

Module Qz2b9f.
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
Import Qzd6b Qz6b5 Qz13e7 Qz13e6 Qz13e5 Qzd62 Qzdb Qz3 Qz1 Qz265e Qzd68 Qz436 Qz46 Qz1158 Qz18b4 Qz2671 Qz2673 Qz2658 Qz1458 Qz1453 Qz60f Qzd63 Qz7e Qzefa Qz1a27 Qz175c Qz19b6 Qz1a3 Qz1967 Qzf0b Qz1a34 Qz67b Qz9fd Qz1d Qz1a11 Qz1654 Qz266b Qz6b0 Qz162 Qzd66.
Open Scope N_scope.

Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
(* Cache arrays can move above bs on a trie miss. Only the cells used
   by the current scan and its caller need to be disjoint from them. *)

Theorem storage_sites_linked input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret (wanted:word 64->Prop) X scope:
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
scoped_storage_sites start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_tables_owning t bs tx msg fence first owns ->linked_block_index en bs ->linked_block_index t bs.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Sites Run Cut End Index.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Name & Size & (Live & CProt) & H & Group & Priv & Dir & Db & AT & Bind & Ready & W & Str & Bound & Buffer & Apart & Ret & RowLow & PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr & slot & ws & item & A & S & Suffix & Alloc & CacheSites & WsLow & WC & (HeadEnd & CacheSeg) & Peer & InitialCache & PI).
pose proof(ArgKey addr A)as Key.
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
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht & os & fs & ws0 & Ptr & Pal & Lim & BL & TL & MF & Fst & Limit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Index as(h0 & old & Ph & (_ & Field) & Link & _).
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
assert(old=r)by(apply(reusable_address_unique en hp hp old r (proj1 Link)(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence).
subst old.
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg (outer & SlotField & Indexed) Get Time.
exact(proj1(proj1(covered_initialized_storage_getter input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Low Tg Sg Arg SlotField Indexed Owned (fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en (index_record_alloc true)pre ->Tables pre ->heap_ptr_at pre h ->exists Z,(forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h) /\(forall b n,Z b n ->segment_apart b n buf 64) /\storage_index_live pre h buf Z /\runtime_tables_owning pre bs tx msg fence first owns /\covers_runtime_lookup pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z & B & Diff0 & LiveZ & C & Rest);exists Z;exact(conj B(conj Diff0(conj LiveZ(conj(proj1 Tb) C)))). }
specialize(Room hp H).
destruct(indexed_block_read_row_separation input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret Link RowLow Room ltac:(lia) H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia) SepBuf CacheSites ltac:(lia) ltac:(lia) ltac:(lia) Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)
as(h & q & P & _ & _ & Eq & Loc & Lq & Rq & Choice).
pose proof(proj1(proj2 Rq))as Slot.
exists h,q;split;[exact P|split;[exact Slot|split;[exact Lq|]]].
destruct End as(h2 & os2 & fs2 & ws2 & H2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & GroupT & _).
destruct(row_binding_member t bs _ _ account_index_table Block ltac:(apply in_or_app;right;left;reflexivity))as(xs & q2 & ys & E & (_ & V) & Width & _).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=q2)by(apply(reusable_address_unique t h h2 q q2 (proj1 Lq)(proj1(proj1 GroupT q2 J)));pose proof(proj2 Slot);cbn[account_index_table record_offset]in V;congruence).
subst q2;exact Width.
Qed.
End Qz2b9f.

Module Qz2ba0.
Import Qz2694 Qz19fe Qz1a01.
Import Qz1.
Import Qz268e Qz26f8 Qz19a2.
Import Qz1445.
Import Qz2a55.
Import Qz2658.
Import Qz266e Qz2a54.
Import Qz26b7.
Import Qz156d Qz22 Qz13e5 Qz437 Qz60f.
Import Qz1a3f Qz2a61.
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
Import Qz1654 Qz13e6 Qz13e2 Qz1d.

Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19b5 Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz39b Qz142a Qz4c1 Qz19bd.
Import Qz15ce Qz19be Qz19c3 Qz19c2 Qz15f5 Qz164a Qz1656 Qz1653 Qz164f Qz164e Qz1652 Qz15f7 Qz15ec Qz67e Qz66d Qz1757 Qz1d Qz14f3.
Import Qz19e2 Qz2a5c Qz19b6 Qz1651 Qz1650 Qz9dc Qz65a Qz19b5 Qz19bb Qz18b4 Qz19b9 Qz19b7 Qz146a Qzd62 Qz14d5 Qz175c Qz1967 Qz18aa Qz15c2 Qz15cf.
Import Qz2a5d Qz1a11 Qz2a62.
Import Qz2a68 Qz2673 Qz9ff Qz19fe.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qz211a Qz1614 Qz2650.
Import Qz2a67 Qz26ba.
Import Qz2a69 Qzf0b Qz19b6.

(* The directory-iterator storage tail carrying S1-S3 next to the iterator rows and peer facts. *)

Import Qz2a75 Qz2a77 Qz2a79 Qz2a78 Qz2a74 Qz2a76 Qz19ae Qz9ec Qz1654.
Import Qz2672 Qz1a40 Qz1657 Qz2671 Qz1822 Qz1553 Qz266f.

(* The initialized storage tail carrying also the transaction record keep. *)
Import Qz2a8d Qz2a8e.
Import Qz2b9e Qz2b65.
Import Qz2b9f Qz1158.
Theorem initialized_protected_tail input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\stable_source_rows u bs tx sources /\(message_warm_order scan msg ->scan_headers u msg) /\protected_payload scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(block_key_address bs) ->
(forall s X,reached storage_outer_tail scan (function_body guestFn_idx_start_storage)s ->Inv s ->Tables X s ->account_scan_workspace s bs tx buf arr msg owns X ->protected_payload scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables (read_mark_regions s t X) t ->account_scan_workspace t bs tx buf arr msg owns (read_mark_regions s t X) ->
storage_iterator_rows t hp0 sources (read_mark_regions s t X) ->
protected_payload scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (read_mark_regions s t X) sources) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
refine(returning_protected_stable_tail start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At) Entry Order Floor ltac:(unfold sourceBase in Low;lia) Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof Live as(((X & Ts & Work & Rows & G & St & Hdr & Cache & Link & ((Prot & Rws & Wy & W24) & TxS)) & Stable) & Obs & Snap).
assert(KB:FLOOKUP(globals s)builder_key=Some(ValWord buf))by(rewrite(system_builder_key_frame sys s _ (path_code _ _ (proj1 M) _ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S & NextData).
destruct Ts as(Reg & Cov & Sep & Header).
assert(Room:forall h,heap_ptr_at s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_ & h0 & parts & records & zones & old & fresh & ix & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-;lia. }
pose proof(reached_return_time _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(start_kept_geometry s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu & os0 & r72 & fs & Hu & B0 & B72 & Tr & Rd & TxHu & Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=block_key_address bs /\len=receipt_region_size(block_key_address bs)arr).
set(extra:=fun b len=>(storage_iterator_segments sources b len \/start_kept bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->reusable_instance_ready s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->instance_ready s hu r).
{ pose proof(proj2(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq & parts0 & records0 & zones0 & old0 & fresh0 & ix0 & Hq & _ & Bp & _ & Gp & StrongP & _).
assert(Ehq:hq=hu)by(unfold heap_ptr_at in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(reusable_bound_rows_agree s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->segment_apart b len buf 64) /\apart_from extra r /\apart_from extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1 & A1 & R1 & I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2 & A2 & R2 & I2).
assert(Ehp:hp=hu)by(unfold heap_ptr_at in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(reusable_address_unique s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_ & (_ & S1) & _);destruct B72 as((_ & S2) & _);change(gas_cell s bs 72=Word(table_address r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len [[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold receipt_region_size;lia]|split;[intros b len [[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold receipt_region_size;lia]|split]].
- intros b len c w [[C|C]|(-> & ->)] Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w [[C|C]|(-> & ->)] Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1 & _).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold receipt_region_size;lia. }
destruct(indexed_workspace_with_scope input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra (scan_live_regions s sources) D Sys (reached_trans _ _ _ _ _ _ At Here) U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W))))) Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0])) S E ltac:(lia))as((Wt & Post) & StableT & Observed & Outer & Kept & NewGeometry & Moved & Row72 & MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(storage_iterator_rows_extend s t hp0 sources X (read_mark_regions s t X) Rows Dom Byte (fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(builder_storage_peer_subset t bs bo buf extra(storage_iterator_segments sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(storage_index_protected_start s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(block_key_address bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold contained_word,receipt_region_size;lia. }
assert(WyT:forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->wlo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold contained_word in Gy;rewrite(GCell y ltac:(lia) ltac:(lia));exact(Wy y ltac:(unfold contained_word;lia) Ly Ky). }
assert(W24T:forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia) ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,contained_word tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow & MovedIx).
assert(KeepStart:owns_kept(start_kept bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(indexed_storage_workspace_layout t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(read_mark_regions s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & NameT & SizeT & (LiveT & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _ & _).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_ & _ & ApRow & _).
assert(Bt:List.Forall2(represents_block_row t bs)block_rows os0).
{ apply(represents_list_kept s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia) block_row_offsets);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->reusable_instance_ready t hpt r).
{ intros r I;apply(rows_kept_ready s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:rows_at_base t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1 & o2 & B1' & B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(reusable_rows_unique t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(fresh_instance_is_reusable t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(reusable_address_unique t hp' hpt r' row(fresh_instance_is_reusable t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(fresh_instance_is_reusable t hpt row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(gas_cell t bs 72=Word(table_address r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:stable_source_rows t bs tx sources).
{ refine(stable_source_step s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:message_warm_order scan msg ->scan_headers t msg).
{ intro Seed.
refine(scan_headers_moved s t bs tx msg fence first owns buf Runtime (Hdr Seed) (conj Grow MovedIx) MsgPeer _).
pose proof Runtime as(hh0 & oss & fss & wss & PtrR & _ & _ & _ & _ & _ & MFR & FHR & _).
apply(scan_message_words s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:linked_block_index bentry bs ->linked_block_index t bs).
{ intro InitialIndex.
pose proof(storage_sites_linked input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X (scan_live_regions s sources) D Sys (reached_trans _ _ _ _ _ _ At Here) U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W))))) Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _ (read_mark_regions s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(scan_observations_trans baseline s t tx wanted Obs Observed)(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))).
Qed.
End Qz2ba0.

Module Qz2ba1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz2640 Qz2692 Qz25eb Qz2693 Qz26ac Qz26ab Qz2b65 Qz146a Qz2f5 Qz19bb Qz1a3f Qz7e Qz50 Qzf0b Qz5 Qz67b Qz9ae Qz1654 Qz5f6.
Open Scope N_scope.
Import Ast.
Local Opaque guestAst guest_table.

(* The packet is a member of the writer's mutable region.  Thus the
   existing frozen-region invariant suffices even after relocation. *)
Lemma scan_packet_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
forall b len,X b len ->segment_apart b len packet 96.
Proof.
intros (( _ & hp & parts & records & zones & old & fresh & index & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & registry & regions & Inv & _) & _)) & _) & _) b len J.
destruct Inv as((_ & Sep & _) & _ & _ & _ & _ & Out & _).
exact(proj1(proj2(proj2(proj2(Sep b len J))))packet 96 Out).
Qed.

Definition tail_cache {F}(mid s:state 64 F)bs pl tx msg fence first X:=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item).

Import Qz211a.
Definition cache_off_sources (X:word 64->N->Prop) sources (p:word 64) k:=
X p k /\forall q l,storage_iterator_segments sources q l ->segment_apart q l p k.

Lemma protected_tail_cache {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
tail_cache mid s bs pl tx msg fence first (cache_off_sources X sources).
Proof.
intros(L & ws & item & W & Data & Peer & Rt & _).
split;[exact L|exists ws,item;split;[exact W|split;[|exact Rt]]].
refine(scan_data_extend s ws bs pl msg X _ item Data _).
intros p k High J;split;[exact J|].
intros q l S;exact(proj1(Peer p k High)q l(or_introl S)).
Qed.

Lemma finish_tail_cache {F}(b mid s final:state 64 F)bs pl tx msg fence first X:
code b=guest_table ->reached builder_incorporation_call b storage_outer_tail mid ->
evaluate(builder_incorporation_call,b)=(None,final) ->
state_frame final=state_frame s ->tail_cache mid s bs pl tx msg fence first X ->
initial_scan_cache final bs pl tx msg fence first X.
Proof.
intros C At Run E (L & ws & item & W & Data & Rt).
apply(initial_cache_enter s final bs pl tx msg fence first X E).
split;[exact L|exists ws,item;split;[|exact(conj Data Rt)]].
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) builder_incorporation_call b _ _ C
ltac:(vm_compute;reflexivity) At))in W.
rewrite <-(f_equal (@globals 64 F) E:globals final=globals s).
rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws)(builder_incorporation_call,b)C
ltac:(vm_compute;reflexivity) _ _ Run);exact W.
Qed.
End Qz2ba1.

Module Qz2ba2.
Import Qz2b97 Qz2b96.
Import Qz26ac Qz2640.
Import Qz26ab Qz2692 Qz25eb Qz46 Qz1654.
Import Qz2694 Qz19fe.
Import Qz2658 Qz13e5 Qz1.
Import Qz268e Qz26f8 Qz19a2.
Import Qz1a11.
Import Qz1a0b.
Import Qz1a02 Qz1a01 Qz19ff.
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
Import Qz19b3 Qz2a3a Qz19f6 Qzd6c Qzd6b Qzdb Qzd62 Qzd68 Qz1 Qz5f5 Qz146a Qz109f Qz5f6 Qz1599 Qz148f Qz19d Qz100d Qz65a Qz12dd Qz7f Qz46 Qz1513 Qz19b2 Qzdea Qz18aa Qz7e.
Import alignment.
Import Qz2a3b Qz19bb Qz18b4 Qz19b5 Qz2651 Qz150b Qz1507 Qz1505 Qz13e6 Qz13e5 Qz9e3 Qz436 Qz60f Qz9ff Qzc6c.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz2a3c Qz2a3d.
Import panLang.
Import Qz2a3e Qz1509 Qz131 Qz6f Qz2f5 Qz18d2 Qz19bb Qz18aa Qzc2d Qz6b0 Qz995 Qz993 Qzd66 Qz6af Qz889 Qzc30 Qz3e.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import Qz14fe Qz1437.
Import Qz19e2 Qz154c Qz66d Qzd6c Qz9fd Qz67b Qz162 Qzdf9.

Import Qz2a50 Qz2a51 Qz2a53 Qz1a40 Qz1a38 Qz1a11 Qz19b5 Qzf0b Qz19b6.

(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz1445.
Import Qz2a55.
Import Qz2658.
Import Qz266e Qz2a54.
Import Qz26b7.
Import Qz156d Qz22 Qz13e5 Qz437 Qz60f.
Import Qz1a3f Qz2a61.
Import list.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qz436.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import Qz3 Qz1 Qzd5c Qzd57 Qzdd9 Qz11fa Qz17 Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.
Import Qzdea Qzc30 Qz6b3 Qzd60 Qz889 Qz9f7.
Import Qz99a Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz13e6 Qz13e2.
Import Qzd68 Qzd6b ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19bc Qz14e8.
Import Qz39b Qz142a Qz4c1 Qz19bd.
Import Qz15ce Qz19be Qz19c3 Qz19c2 Qz15f5 Qz164a Qz1656 Qz1653 Qz164f Qz164e Qz1652 Qz15f7 Qz15ec Qz67e Qz66d Qz1757 Qz1d Qz14f3.
Import Qz19e2 Qz2a5c Qz1651 Qz1650 Qz9dc Qz65a Qz19b5 Qz18b4 Qz19b9 Qz19b7 Qz146a Qzd62 Qz14d5 Qz175c Qz1967 Qz18aa Qz15c2 Qz15cf.
Import Qz2a5d Qz1a11 Qz2a62.
Import Qz2a68 Qz2673 Qz9ff Qz19fe.
Import Qz1614 Qz2650.
Import Qz2a67.
Import Qz2a69 Qz1a40 Qz2672 Qz266f Qzf0b Qz19b6.

Import Qz2a74 Qz2a78 Qz2a7a Qz2a77 Qz2a79 Qz19ae Qz9ec.
Import Qz2a75 Qz1a3f Qz19bb.
Import Qz26b7 Qz26ba Qz211a.


Import Qz26aa Qz2a8c Qz1445 Qz266e Qz1a22 Qz6b5 Qzd66 Qzefa Qz9fd Qzdb.
(* At the end of the account scan, the retained block-read row belongs
   to the extended group. The storage index still lies below the buffer. *)
Import Qz2b60 Qz2b65 Qz26be Qz26bd.
Import Qz2a9a Qz2ba0 Qz9ae.
(* Source identities at the builder entry are retained all the way to the merge. *)
Import Qz2a8d Qz2a8f Qz2a1a.
Import Qz15e6 Qz1a91.
Import Qz1158.
Import Qz2ba1.
Import Qz2b8a.
Import Qz2b8b Qz26f8.
Theorem protected_builder_step input ctxt s0 k out(sys:state 64 HostMemory.HostMemory) en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop) hp0 outer sources (len0:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz1d.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->w2n bs+80<=w2n(block_key_address bs) ->w2n bo+72<=floor ->
block_outer_empty b bs ->storage_iterator_directory b tx hp0 outer sources ->storage_iterator_rows b hp0 sources seed ->
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
message_warm_order b msg ->w2n msg+176<=w2n fence+len0 ->
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 (storage_iterator_segments sources) ->
account_ceiling b fence ->(forall hp,heap_ptr_at b hp ->w2n hp<=w2n fence+len0) ->
(wanted (pl+n2w 48)%w /\
initial_scan_cache b bs pl tx msg fence first seed /\
forall (_:exists v,registered_storage_table sources v),
scan_row_seed b bs pl msg sources /\
forall mid,reached builder_incorporation_call b storage_outer_tail mid ->
let Loop:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\storage_index_protected u bs tx buf arr) /\index_message_separation u msg) /\index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx in
(forall s X,reached storage_outer_tail mid(function_body guestFn_idx_start_storage)s ->Done s ->scan_headers s msg ->Loop X s ->account_scan_workspace s bs tx buf arr msg owns X ->protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop (read_mark_regions s t X) t ->account_scan_workspace t bs tx buf arr msg owns (read_mark_regions s t X) ->
storage_iterator_rows t hp0 sources (read_mark_regions s t X) ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (read_mark_regions s t X) sources)) ->
evaluate(builder_incorporation_call,b)=(None,final) ->
(exists Z,indexed_storage_loop_state final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
initial_scan_cache final bs pl tx msg fence first (cache_off_sources Z sources) /\
storage_iterator_rows final hp0 sources Z /\storage_iterator_directory final tx hp0 outer sources /\
account_scan_workspace final bs tx buf arr msg owns Z /\stable_source_rows final bs tx sources /\
builder_storage_peer_facts final bs bo buf(storage_iterator_segments sources)) /\
(linked_block_index b bs ->linked_block_index final bs) /\builder_rows_carry b bs bo arr tx buf lo final /\(forall a,contained_word tx 72 a ->memory final a=memory b a) /\index_scan_observations b final tx wanted /\builder_cache_layout final dir /\scan_headers final msg /\storage_cache_layout final bs.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0 (WantedPl & InitCache & Sites0) Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a /\scan_input_words pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n sponge_frontier)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a /\w2n a+8<=floor).
{ intros a [W|(L0 & _ & E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a).
{ intros a [W|(L0 & _ & E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->index_scan_word owns lo bs arr buf a).
{ intros a [W|(L0 & E)];[exact(Words a W)|].
exact(scan_input_word_owned bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia) L0 ltac:(lia) E). }
destruct(carry_cache_arrays b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed (storage_iterator_segments sources)
True Seed Ceiling Limit0 (fun _=>InitCache))as(Extra & Joined & InsideEx & Bind).
set(AllParts:=fun p k=>storage_iterator_segments sources p k \/ Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0).
{ intros p k0 [J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(handoff_sources input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)
as(mid & TailS & (((Facts & Sep) & Dsc & KeepN) & LinkMid & WarmMid & Src & SnapMid & Em & CarryMid & TxMid) & Empty & LastS).
pose proof(fun a (W:wanted a)=>KeepN a (or_introl W))as Keep.
destruct LastS as(endTail & returnTail & Eval & Exit & Clock).
destruct Facts as(Y & Ext & (RegisteredMid & NamedSpan & SepMid & ReadMid & CoverMid) & WorkMid).
assert(HeadFloor:storage_index_header_floor mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd (table_address ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof Src as(Slab & RtAll & KeepAll & Kai).
pose proof(runtime_subset mid bs tx msg fence first (fun p k=>owns p k \/storage_iterator_segments sources p k) _ RtAll
ltac:(intros p k0 [J|J];[now left|right;now left]))as Rt.
assert(Kept:owns_kept(storage_iterator_segments sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsMid & _).
pose proof(storage_iterator_directory_snapshot b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(storage_iterator_rows_extend b mid hp0 sources seed Y Rows0 (proj1 SnapMid) (proj1(proj2 SnapMid)) Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns (storage_iterator_segments sources) Rt NamedSpan Before Hi
(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(block_key_address bs))by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia).
pose proof(reached_trans _ _ _ _ _ _ SiteS(reached_trans _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(stable_source_seed mid bs tx msg fence first owns sources Rt (Em Emp))as St.
destruct(Bind Logic.I)as(ws0 & item & W0 & Data & EqExtra).
pose proof(proj1 InitCache)as Lpl.
assert(Mb:=path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build))).
assert(Input:index_scan_observations b mid tx (scan_input_words pl bs)).
{ split;[exact Dsc|].
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite frame_slot_offset in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(RowSeed:scan_row_seed b bs pl msg sources).
{ destruct(classic(exists v,registered_storage_table sources v))as[Used|NoneUsed].
- exact(proj1(Sites0 Used)).
- intros w q V Name Scan p len High c k0 (r & Ir & Width & Seg).
exfalso;apply NoneUsed;exists(table_address r),r;exact(conj Ir(conj eq_refl Width)). }
assert(CacheMid:protected_payload mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources).
{ refine(protected_entry b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources item len0 AllParts ws0 seed
Src RegisteredMid NamedSpan Hi _ AllInside RowSeed Lpl W0 _ Data Ext (proj1 SnapMid)(proj1(proj2 SnapMid))Input).
- intros p k0 J;right;now rewrite EqExtra.
- rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) builder_incorporation_call b _ _ (proj1 Mb)
ltac:(vm_compute;reflexivity) TailS));exact W0.
}
assert(HdrMid:message_warm_order mid msg ->scan_headers mid msg).
{ destruct Rt as(hM & oM & fM & wM & _ & _ & _ & _ & TX & FM & _).
exact(scan_headers_at_mid mid msg dir buf NamedSpan ltac:(lia)). }
assert(End:exists u Z,scan_headers u msg /\protected_payload mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources /\state_frame final=state_frame u /\
indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
account_scan_workspace u bs tx buf arr msg owns Z /\storage_iterator_rows u hp0 sources Z /\
builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\stable_source_rows u bs tx sources /\
(linked_block_index b bs ->linked_block_index u bs) /\builder_rows_carry b bs bo arr tx buf lo u /\(forall a,contained_word tx 72 a ->memory u a=memory b a) /\
index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx).
{ destruct(classic(exists v,registered_storage_table sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts & Slot & Ready & Term).
destruct(indexed_item_values mid hp0 outer sources (proj1 Ready)
(indexed_values_of_terminals mid hp0 outer sources Ready Term))as(count & order & nodes & Count & _ & _ & Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite <-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i & v & _ & _ & V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:withdrawal_empty_outer mid).
{ exists tx,(table_address outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;split;[exact(HdrMid WarmMid)|split];[exact CacheMid|].
exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))
(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj LinkMid(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(storage_outer_snapshot_start mid tx))))))))))). }
pose proof(Sites0 Used)as(_ & SiteMid).
pose proof(SiteMid mid TailS)as Sites.
assert(AtEnd:=initialized_protected_tail input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey
(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj CacheMid(conj LinkMid(conj CarryMid TxMid))))))))))Sep)(conj(conj Dsc Keep)(storage_outer_snapshot_start mid tx)))
ltac:(lia) ArrFloor ltac:(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in *;unfold lo in L;lia) ltac:(unfold lo in L;lia) ltac:(lia) BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey
(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1 & T1 & W1 & R1 & G1 & _ & _ & _ & _ & ((P1 & _) & _)) & S1) & O1 & N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1))) ltac:(destruct Live as(((x1 & _ & _ & _ & _ & _ & HM & _) & _) & _);exact(HM WarmMid)) Ts Work Payload)
Eval ltac:(lia)).
destruct AtEnd as(((Z & Post & Work & RowsDone & GeoDone & StableDone & HeaderEnd & PayloadDone & LinkDone & (CarryDone & TxDone)) & StableZ) & Obs & Snap).
exists endTail,Z;split;[exact(HeaderEnd WarmMid)|split];[exact PayloadDone|].
exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj LinkDone(conj CarryDone(conj TxDone(conj Obs Snap)))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail & Z & Header & Protected & Exit & Post & Work & RowsDone & GeoDone & StableDone & LinkDone & CarryDone & TxDone & Obs & Snap).
pose proof(indexed_storage_loop_frame endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(registered_scan_with_tables final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN & osN & fsN & wsN & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsN & _).
pose proof(storage_outer_snapshot_frame mid endTail final tx Exit Snap)as SnapN.
pose proof(protected_tail_cache mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected)as CacheDone.
pose proof(finish_tail_cache b mid endTail final bs pl tx msg fence first (cache_off_sources Z sources) (proj1 Mb) TailS Run Exit CacheDone)as FinalCache.
split;[exists Z;split;[exact LF|refine(conj FinalCache _);split;[exact(storage_iterator_rows_frame endTail final hp0 sources Z Exit RowsDone)|split;[exact(storage_iterator_directory_snapshot mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(account_workspace_frame endTail final bs tx buf arr msg owns Z Exit Work)(conj(stable_source_frame endTail final bs tx sources Exit StableDone)(builder_storage_peer_frame endTail final bs bo buf _ Exit GeoDone)))]]]|split;[intro Link;exact(block_index_frame endTail final bs Exit(LinkDone Link))|split]].
- destruct CarryDone as(P1 & R1 & W1 & B1);split;[exact(storage_index_protected_frame endTail final bs tx buf arr Exit P1)|split;[exact(represented_rows_frame endTail final bs _ Exit R1)|split]].
+ intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+ intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split.
2:{ split;[exact(scan_observations_trans b endTail final tx wanted Obs(scan_observations_same_frame endTail final tx wanted Exit))|].
assert(KeysEnd:FLOOKUP(globals endTail)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws")).
{
rewrite <- (f_equal (@globals 64 HostMemory.HostMemory) Exit:globals final=globals endTail).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) builder_incorporation_call b _ _ (proj1 Mb)
ltac:(vm_compute;reflexivity) TailS)).
exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(builder_incorporation_call,b)(proj1 Mb)
ltac:(vm_compute;reflexivity) _ _ Run). }
split.
2:{ split;[exact(scan_headers_frame endTail final msg Exit Header)|].
exact(storage_cache_layout_same endTail final bs Exit
(scan_storage_cache_layout mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd)). }
apply(builder_layout_same endTail final dir Exit);split.
- exact(scan_read_layout mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia) ArrFloor).
- exact(scan_zone_layout mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia) ArrFloor). }
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End Qz2ba2.

Module Qz2ba3.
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

Import Qz1e5b Qz6b5 Qz11fa Qz19b1 Qzc30 Qz50 Qz1967 Qzd6c Qzf0b Qz67b Qz9fd Qz1654 Qz1a40 Qz2672 Qz211a Qz889.
Open Scope N_scope.

(* Keep the original block and transaction rows, including a populated
   outer table. The read-mark row at bs+72 may change during the scan. *)
Definition history_stable_rows {F}(origin s:state 64 F)bs tx sources:=
exists h os fs,List.Forall2(represents_block_row s bs)block_rows os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\
(forall r,List.In r(os++fs) ->reusable_instance_ready s h r) /\
(forall r,List.In r(os++fs) ->apart_from(storage_iterator_segments sources)r) /\owns_kept(start_kept bs tx(os++fs)) origin s.

Lemma history_stable_match {F}(origin s:state 64 F)bs tx sources h os fs:
history_stable_rows origin s bs tx sources ->
List.Forall2(represents_block_row s bs)block_rows os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s h r) ->
(forall r,List.In r(os++fs) ->apart_from(storage_iterator_segments sources)r) /\
owns_kept(start_kept bs tx(os++fs)) origin s.
Proof.
intros(h0 & os0 & fs0 & B & T & R & Apart & Earlier) Bl Tr Ready.
assert(Eo:os0=os)by(exact(reusable_rows_unique s h0 h bs _ _ _ B Bl
(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(reusable_rows_unique s h0 h tx _ _ _ T Tr
(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
subst os0 fs0;exact(conj Apart Earlier).
Qed.

Lemma history_stable_step {F}(origin s t:state 64 F)bs tx sources h os fs:
history_stable_rows origin s bs tx sources ->
List.Forall2(represents_block_row s bs)block_rows os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s h r) ->
w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept(start_kept bs tx(os++fs))s t ->
history_stable_rows origin t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(represents_list_kept s t bs _ _ 72 D LB block_row_offsets
(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(represents_list_kept s t tx _ _ 72 D LT tx_record_offsets
(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(rows_kept_ready s t h h bs tx _ D Byte(N.le_refl _) Keep R).
- destruct(history_stable_match origin s bs tx sources h os fs St B T R)as(Away & Earlier).
split;[exact Away|].
intros b len a J C;exact(eq_trans(Keep b len a J C)(Earlier b len a J C)).
Qed.

Lemma history_stable_writer {F}(origin s t:state 64 F)bs tx msg fence first owns X sources:
runtime_tables_owning s bs tx msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
history_stable_rows origin s bs tx sources ->history_stable_rows origin t bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & B & T & MF & Fst & Limit & _ & _ & Bl & Tr & W & Group & _) Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(history_stable_step origin s t bs tx sources h os fs St Bo Tr
(fun r I=>proj1(proj1 Group r(Incl r I))) _ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:lookup_layout_cell bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r & I & S)]].
- left;unfold contained_word in *;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p & k & A & L);exact(Keep p k a A L).
Qed.

Lemma history_stable_frame {F}(origin s t:state 64 F)bs tx sources:
state_frame t=state_frame s ->history_stable_rows origin s bs tx sources ->history_stable_rows origin t bs tx sources.
Proof.
intros Frame (h & os & fs & B & T & R & Apart & Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(represents_block_row(state_frame t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(represents_block_row(state_frame t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(reusable_ready_frame s t h r Frame(R r I)).
- split;[exact Apart|].
intros b len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Em b len a J C)).
Qed.

Lemma history_stable_seed {F}(s:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) sources:
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/storage_iterator_segments sources b n) ->
history_stable_rows s s bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & Group & _).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|intros b len a J C;reflexivity];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End Qz2ba3.

Module Qz2ba4.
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
Import Qzd6b Qz2640 Qz6b5 Qzd62 Qz266e Qzdb Qz3 Qz1edc Qzd68 Qz171d Qz15e6 Qz2671 Qz2b89 Qz2a9d Qz19b1 Qzc30 Qzefa Qz2ba3 Qz1a27 Qz175c Qz19b6 Qzd6c Qzf0b Qz5 Qz2a19 Qz9fd Qz9ec Qz1a11 Qz1a40 Qz211a Qz1a8d Qz19ae Qz162 Qz1175 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem history_registered_group {F}(start s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X (extra reserve:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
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
runtime_tables_owning s bs tx msg fence first extra ->
(forall r,List.In r sources ->table_bytes r=32 ->apart_from extra r) ->
(forall b k,reserve b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n tx) ->
(forall h old,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s h r) ->forall r,List.In r old ->apart_from reserve r) ->
exists hp old others,top_state s hp (fun b k=>merge_protected bs tx extra b k \/reserve b k) bs tx arr old others /\
(forall v,registered_storage_table sources v ->inner_member others v).
Proof.
intros owns bytes Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Limits Prior.
destruct(indexed_storage_workspace_layout s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & _).
pose proof(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(runtime_combine s bs tx msg fence first owns (fun _ _=>False) extra
(runtime_subset s bs tx msg fence first (fun b k=>owns b k \/False) owns (proj1 Reg) ltac:(intros b k [J|J];[exact J|contradiction])) Extra)as Combined.
destruct Reg as(_ & top & parts & records & zones & os & fs & ix & Pt & _ & Os & _ & Gr & Strong & _).
pose proof Combined as(hp & old & fresh & warm & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Old & Fresh & _ & Group & ND & Bounds).
assert(Eh:hpt=hp)by(unfold heap_ptr_at in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold heap_ptr_at in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(reusable_rows_unique s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->instance_ready s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=fun b k=>merge_protected bs tx extra b k \/reserve b k).
assert(Inc:forall b k,merge_protected bs tx extra b k ->owns b k \/False \/extra b k).
{ intros b k [[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->apart_from(storage_iterator_segments sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(reusable_address_unique s hp hp r' row (proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(fresh_instance_is_reusable s hp row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(gas_cell s bs 72=panSem.Word(table_address r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->reusable_instance_ready s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(history_stable_match start s bs tx sources hp o1 fresh St B1 Fresh R1)as(Gap & _).
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:reusable_instance_group s hp (fun b k=>Rgn b k \/storage_iterator_segments sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G & Apart).
split;[exact G|intros b k c l [[O|P]|S] Seg].
+ exact(Apart b k c l(Inc b k O) Seg).
+ apply in_app_or in I as[J|J];[exact(Prior hp old Old Rd r J b k c l P Seg)|].
destruct(forall2_in_right _ _ _ r Fresh J)as(spec & Ispec & ((_ & Slot) & _)).
pose proof(Fields spec(table_address r)Ispec Slot).
pose proof(reusable_segment_above_address s hp r c l G Seg).
destruct(Limits b k P)as(_ & _ & Cut);left;lia.
+ exact(Avoid r I b k c l S Seg).
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;exact(proj1(nodup_app_inv _ _ ND)). }
assert(Src:forall r,List.In r sources ->table_bytes r=32 ->reusable_instance_ready s hp r /\w2n tx+72<=w2n(table_address r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B & Key & Str & Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min & Ak & An & Ao & _ & Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->table_bytes r=32 ->apart_from Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready & Lo).
pose proof(reusable_segment_above_address s hp r c l Ready Seg).
destruct J as[J|P];[|destruct(Limits b k P)as(_ & _ & Cut);left;lia].
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
assert(Wide:forall b k,Rgn b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [O|P];[exact(Bounds b k(Inc b k O))|].
destruct(Limits b k P)as(Lb & Lk & Cut).
destruct(Bounds tx 72 (or_introl OT))as(_ & _ & Hi);lia. }
destruct(merge_source_top_apart s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U
Wide K L T (or_introl(or_introl(or_introl(conj eq_refl eq_refl))))(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
Rows Fields Src Pair Away)as(others & Top & Cover).
exists hp,old,others;exact(conj Top Cover).
Qed.
End Qz2ba4.

Module Qz2ba5.
Import Qz2b77 Qzdb Qz162.
Import Qz2b88 Qz2aa0 Qz175c.
Import Qz2b7d.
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
Import Qzd6b Qzd62 Qz266e Qzdb Qz3 Qz161 Qzd68 Qz17 Qz2a9f Qz2b89 Qz19b1 Qz7e Qz2b8d Qz2ba4 Qz2ba3 Qz1a27 Qz19b6 Qzf0b Qz5 Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz26ba Qz211a Qz19ae Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem beacon_previous_registry {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (extra:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
runtime_tables_owning s bs tx msg fence first extra ->
(forall r,List.In r sources ->table_bytes r=32 ->apart_from extra r) ->
exists h rows peers oldOwn,
top_state z h oldOwn bs tx arr rows peers /\
oldOwn (n2w 88:word 64)(w2n bs+80-88) /\
(forall b k,extra b k ->oldOwn b k) /\
(exists bound,prior_frontier z bs dir bound /\w2n bound<=w2n h /\
forall start,heap_ptr_at s start ->w2n start<=w2n bound) /\
merge_target_floor z bs arr /\(forall later:word 64,w2n h<=w2n later ->prior_block_inners z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
assert(Stable:history_stable_rows s s bs tx sources).
{ destruct St as(h & os & fs & B & F0 & Ready & Away & _).
exists h,os,fs;refine(conj B(conj F0(conj Ready(conj Away _)))).
intros b len a Part Cell;reflexivity. }
destruct(history_registered_group s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X
extra (fun _ _=>False) Reg Work Stable Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep
ltac:(intros b k Bad;contradiction) ltac:(intros h os Bl Rd r In b k c len Bad;contradiction))
as(hp & old & others & Top & Cover).
destruct(merge_directory_seed s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw & Seed).
destruct(previous_merge_inners initial s z ret hp _ bs tx arr old others _ bw _ M At Top Seed Run)
as(h & rows' & peers & Final & All).
pose proof(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
destruct(merge_run_route s z ret Run)as(y & Route & Tail).
destruct(merge_from_empty_block_floor initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
hp _ old others _ bw _ M At Route Tail Room Begin Top Seed (Empty bw(proj1 Seed)))as(_ & (bound & Le & Frontier & Ceiling) & Late & _).
assert(Age:forall start,heap_ptr_at s start ->w2n start<=w2n bound).
{ intros start H;pose proof(proj1 Top)as P.
unfold heap_ptr_at in P,H;rewrite P in H;injection H as <-;exact Le. }
exists h,rows',peers,(fun b k=>merge_protected bs tx extra b k \/False).
split;[exact Final|split;[left;right;left;split;reflexivity|split;[|exact(conj (ex_intro _ bound(conj Frontier(conj (Ceiling h(proj1 Final)) Age)))(conj Late All))]]].
intros b k J;left;right;right;exact J.
Qed.
End Qz2ba5.

Module Qz2ba6.
Import Qz2b77 Qz162.
Import Qz2b7d.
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
Import Qzd6b Qzd62 Qz266e Qzdb Qz3 Qz161 Qzd68 Qz17 Qz2a9f Qz2b89 Qz19b1 Qz7e Qz2b8d Qz2ba4 Qz2ba3 Qz1a27 Qz19b6 Qzf0b Qz5 Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz26ba Qz211a Qz19ae Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2ba5 Qz2640 Qz18b3 Qz67b.

Lemma shorten_runtime_packet {F}(s:state 64 F)bs tx msg fence first packet bytes X:
runtime_tables_owning s bs tx msg fence first X ->X packet bytes ->96<=bytes ->
runtime_tables_owning s bs tx msg fence first (fun p k=>(p=packet /\k=96) \/False).
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds) Part Size.
exists h,os,fs,ws;do 13(split;[assumption|]).
specialize(Bounds packet bytes Part).
split;[split;[|exact Pairs]|split;[exact ND|intros b k [(-> & ->)|[]];lia]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|].
intros b k c l [(-> & ->)|[]] P.
specialize(Ap packet bytes c l Part P);unfold segment_apart in *;lia.
Qed.

Theorem beacon_packet_registry {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (extra:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
runtime_tables_owning s bs tx msg fence first extra ->
(forall r,List.In r sources ->table_bytes r=32 ->apart_from extra r) ->
96<=bytes ->(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
exists h rows peers oldOwn,
top_state z h oldOwn bs tx arr rows peers /\
oldOwn (n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96 /\
(forall b k,extra b k ->oldOwn b k) /\
(exists bound,prior_frontier z bs dir bound /\w2n bound<=w2n h /\
forall start,heap_ptr_at s start ->w2n start<=w2n bound) /\
merge_target_floor z bs arr /\(forall later:word 64,w2n h<=w2n later ->prior_block_inners z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep Size Late.
pose proof(shorten_runtime_packet s bs tx msg fence first packet bytes owns (proj1 Reg)
(or_intror(conj eq_refl eq_refl)) Size)as Packet.
pose proof(runtime_combine s bs tx msg fence first (fun p k=>p=packet /\k=96) (fun _ _=>False) extra Packet Extra)as Together.
destruct(beacon_previous_registry initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X _
Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Together)
as(h & rows' & peers & oldOwn & Top & Prefix & All & Ready).
{ intros r I Width b len c k [(-> & ->)|[[]|Part]] Piece.
- left;pose proof(Late r I Width).
pose proof(reusable_table_start s hp0 r c k (proj1(R r I Width)) Piece);lia.
- exact(Sep r I Width b len c k Part Piece). }
exists h,rows',peers,oldOwn;split;[exact Top|split;[exact Prefix|split;[|split;[|exact Ready]]]].
- apply All;left;auto.
- intros b k J;apply All;right;now right.
Qed.
End Qz2ba6.

Module Qz2ba7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz155b Qz1551 Qz13e7 Qze9e Qzea0 Qzebe Qze95 Qz4c6 Qz4ab Qze5 Qz46 Qze83 Qze81 Qz2f5 ProtectedGlobal Qz2a5 Qzdb Qzd77 Qzd6b Qzd62 Qz1c8 Qz162 Qz4b Qz50 Qz60f Qz2a0 Qz39b Qz2ff Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1a3 Qz1.
Import Qz1585 Qz2b73 Qz2b72 Qz1550 Qz14e7 Qz67b Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz2b67 Qz14e7 Qz9fd.
Definition bounded_reads (area:word 64->N->Prop) (tx b:word 64) len:=
w2n b+len<=w2n tx /\area b len.

Lemma read_ceiling {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n tx).
Proof.
intros(h & ps & rs & zs & D & Snap & Ix & L & B & Regions & Pieces & Index & _).
exists h,ps,rs,zs;do 6(split;[assumption|]);split.
- intros b len P;exact(proj1(Pieces b len P)).
- intros item I R b len P;exact(proj1(Index item I R b len P)).
Qed.

Section RegionStores.
Variable area:word 64->N->Prop.
Local Lemma history_outside_message {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h & old & fresh & warm & H & _ & _ & _ & TxFit & Low & High & First & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct C as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Weak:withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor (w2n fence)).
{ exists hp,parts,records,zones;split;[exact Dir|split;[exact Snap|split;[exact Ix|split;[exact Floor|split;[exact Bound|split;[exact Regions|]]]]]].
split;[intros b len P;pose proof(proj1(proj1 Reads b len P));lia|].
intros item I R b len S;pose proof(proj1(proj1(proj2 Reads) item I R b len S));lia. }
pose proof(catalog_outside_message_frame s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Weak Ptr Top D B Names Index Keep)as After.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor _
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ After)).
destruct Snap as(os & fs & Bl & Tr & Group & _).
destruct(Ix hp os fs Ptr Bl Tr Group)as(item & Name & _ & _ & Ready & _).
assert(Seed:history_frozen s directory (w2n tx) parts records zones item).
{ exists hp;split;[exact Dir|split;[|auto]];split.
- intros b len P;exact(proj1(proj1 Reads b len P)).
- intros i I R b len P;exact(proj1(proj1(proj2 Reads) i I R b len P)). }
assert(Frame:forall b len,directory_read_piece s hp directory parts records zones b len \/instance_segments item b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len [P|P] a (L & R).
- pose proof(proj1(proj1 Reads b len P));apply Keep;[lia|left;lia].
- pose proof(proj1(proj1(proj2 Reads) item Name Ready b len P));apply Keep;[lia|left;lia]. }
destruct(history_frozen_step s t directory _ _ _ _ _ hp hp Seed M Ptr Top (N.le_refl _) D B Names Index Frame)
as(final & Last & _ & _ & New).
exists final,parts,records,zones;split;[exact Last|].
exact(catalog_reads_within_frame s t hp final directory parts parts records zones _ item Dir Reads
(fun b len P=>Frame b len(or_introl P)) Name Index Ready New).
Qed.

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false].
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.

Local Lemma dispatch_catalog_message_frame (s t:state 64 F) p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k depth) p (Check k In) s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(history_outside_message s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover (path_mapped _ _ _ _ M At) G Bound Ptr Top Domain Byte
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.

Theorem history_delegated_result (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
evaluate(delegated_result_tail,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(delegated_result_tables en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem history_final_dispatch (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(finished_dispatch_tables start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.

End RegionStores.
End Qz2ba7.

Module Qz2ba8.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.


Import Qz2b8a Qz2b73 Qz2ba7 Qz1550 Qz2b67 Qz2b72.

Import Qz2b96 Qz2b66 Qz1430 Qz19e4 Qz1431.

Definition outside_cache (s:S)(b:word 64) len:=
forall w item,live_cache s w item ->forall c k,instance_segments item c k ->segment_apart b len c k.

Lemma cache_area_seed (s:S) dir:
cache_read_layout s dir ->cache_zone_layout s dir ->history_read_seed s (bounded_reads (outside_cache s)).
Proof.
intros(h & ps & rs & zs & ix & D & Name & Ready & Gap) (h0 & more & others & extras & Alt & Away) hp tab H A.
pose proof(proj1 D)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
rewrite(proj1(proj2 D))in A;injection A as <-.
destruct(catalog_reads_before_frontier s hp dir ps rs zs(w2n hp) D (N.le_refl _))as(B & I).
pose proof(proj1 Alt)as Ptr0;unfold heap_ptr_at in Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
exists hp,more,(necessary_record s hp dir),extras.
refine(conj(minimize_directory s hp dir more others extras Alt)(conj _(conj _ _))).
- intros b len J;pose proof(necessary_piece s hp dir more ps rs extras zs b len D J)as P;split;[exact(B b len P)|].
intros w item Live;exact(Gap w item Live b len (or_introl P)).
- intros q N R b len P;split;[exact(I q N R b len P)|].
assert(q=ix).
{ refine(reusable_address_unique s hp hp q ix (fresh_instance_is_reusable _ _ _ R)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in N;now injection N. }
subst q;intros w item Live;exact(Gap w item Live b len (or_intror P)).
- intros ad R k;pose proof(R _ _ _ Alt)as A0.
destruct Alt as(_ & _ & _ & _ & _ & [Lists _ _ _ _ Limit]).
refine(resident_list_enlarge s (extras ad k) _ ad _ _ _ (Lists ad A0 k)).
intros b len Z;split;[exact(Limit ad k b len A0 Z)|].
intros w item Live c n Q;exact(Away w item Live c n Q ad k b len A0 Z).
Qed.

(* Directory witnesses may change while the cache retains its identity. *)
Lemma cache_area_layout (s t:S)dir tx parts records zones ix w item:
history_reads_within t dir (bounded_reads (outside_cache s) tx) ->
history_frozen t dir (w2n tx) parts records zones ix ->
live_cache s w item ->witness_storage_cache t tx w item ->
cache_read_layout t dir.
Proof.
intros(h & ps & rs & zs & D & B & I & _)(hp & Dir & _ & Name & Ready) Prior
(World & (_ & Slot) & _ & _ & R).
pose proof(proj1 D)as H;pose proof(proj1 Dir)as A;unfold heap_ptr_at in H,A;rewrite H in A;injection A as <-.
exists h,ps,rs,zs,ix;refine(conj D(conj Name(conj Ready _))).
intros v q (top & _ & _ & _ & _ & W & (_ & SlotQ) & _ & _ & Rq) b len Read.
rewrite World in W;injection W as <-.
assert(q=item).
{ refine(reusable_address_unique t top tx q item (fresh_instance_is_reusable _ _ _ Rq)
(fresh_instance_is_reusable _ _ _ R) _);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct Read as[P|P].
- exact(proj2(B b len P) w item Prior).
- exact(proj2(I ix Name Ready b len P) w item Prior).
Qed.

Lemma resident_directory {F}(s:state 64 F)hp dir ps rs zs area:
catalog_directory s hp dir ps rs zs ->resident_reads s rs area ->
catalog_directory s hp dir ps rs (common_list_zones zs (fun _ _=>area)).
Proof.
intros(H & Name & Minimum & Bounds & Index & [L R C A P B]) Lists.
refine(conj H(conj Name(conj Minimum(conj Bounds(conj Index _)))));constructor.
- intros ad Known k;exact(common_resident_list s zs (fun _ _=>area) ad k (L ad Known k)(Lists ad Known k)).
- exact R.
- intros ad k b len Known [(v & n & Z & Low & High) _].
destruct(C ad k v n Known Z)as(x & size & Own & Start & End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len Known Other [(v & n & Z & Low & High) _].
destruct(A ad peer k v n Known Other Z);unfold segment_apart;lia.
- intros ad peer k j Known Other Ne b len q size [(v & n & Z & Low & High) _] [(w & m & Q & Start & End) _].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold segment_apart;lia.
- intros ad k b len Known [(v & n & Z & Low & High) _];specialize(B ad k v n Known Z);lia.
Qed.

Lemma cache_area_zones (s t:S)dir tx w item:
history_reads_within t dir (bounded_reads (outside_cache s) tx) ->
live_cache s w item ->witness_storage_cache t tx w item ->
cache_zone_layout t dir.
Proof.
intros(h & ps & rs & zs & D & _ & _ & Lists) Prior (World & (_ & Slot) & _ & _ & R).
exists h,ps,rs,(common_list_zones zs (fun _ _=>bounded_reads (outside_cache s) tx)).
split;[exact(resident_directory t h dir ps rs zs _ D Lists)|].
intros v q (top & _ & _ & _ & _ & W & (_ & SlotQ) & _ & _ & Rq) c k Seg ad j b n Known
[_ (p & len & (_ & Gap) & Lo & Hi)].
rewrite World in W;injection W as <-.
assert(q=item).
{ refine(reusable_address_unique t top tx q item (fresh_instance_is_reusable _ _ _ Rq)
(fresh_instance_is_reusable _ _ _ R) _);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct(Gap w item Prior c k Seg);unfold segment_apart;lia.
Qed.
End Qz2ba8.

Module Qz2ba9.
Import Qz2ba8.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.


Import Qz2b8a Qz2b73 Qz2ba7 Qz1550 Qz2b67 Qz2b72.

Import Qz2b96 Qz2b66 Qz1430 Qz19e4 Qz1431.

Import Qz2b68 Qz21b1.

(* No list payload reads or cache lookups are needed in the merge.
   Compare the same cache at its two endpoints. *)
Lemma merge_zone_frame (s t:S)dir ws item:
carries_residents s t dir ->
live_cache s ws item ->live_cache t ws item ->
cache_zone_layout s dir ->cache_zone_layout t dir.
Proof.
intros Pass Old New (hp & ps & rs & zs & D & Gap).
set(area:=fun b len=>forall c k,instance_segments item c k ->segment_apart b len c k).
assert(Seed:resident_area s dir area).
{ exists hp,ps,rs,zs;split;[exact D|].
destruct D as(_ & _ & _ & _ & _ & [Lists _ _ _ _ _]).
intros ad A k;refine(resident_list_enlarge s (zs ad k) area ad _ _ _ (Lists ad A k)).
intros b len Z c n I;exact(Gap ws item Old c n I ad k b len A Z). }
destruct(Pass area Seed)as(h & a & r & z & Dir & L).
exists h,a,r,(common_list_zones z (fun _ _=>area));split.
- exact(resident_directory t h dir a r z _ Dir L).
- intros w q Q c k J ad i b n A [_ (u & m & Safe & Lo & Hi)].
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
destruct(Safe c k J);unfold segment_apart;lia.
Qed.
End Qz2ba9.

Module Qz2baa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.

Definition merged_cache (start t:state 64 HostMemory.HostMemory) (bs arr packet:word 64):=
( exists hp world item,heap_ptr_at t hp /\witness_cache_after_workspaces start world /\
witness_storage_cache t hp world item /\cache_placed t world bs /\
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\
represented_rows t bs (fun old=>forall r,List.In r old ->
forall c k,instance_segments r c k ->segment_apart b len c k))) /\
forall h world q,heap_ptr_at t h ->witness_storage_cache t h world q ->
forall b len,instance_segments q b len ->~contained_word b len (packet+n2w 40)%w.

(* A merge needs the block rows and a frame for the cache. Warm tables
   may be discarded here. *)
Lemma merge_cache_post (start s t w:state 64 HostMemory.HostMemory)bs pl msg tx arr hp old others (owns:word 64->N->Prop) ws item (packet:word 64):
88<=w2n pl ->w2n arr+128<=w2n msg+176 ->
w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data s ws bs pl msg (scan_high_arrays msg item) item ->
(forall b len,scan_high_arrays msg item b len ->segment_apart b len packet 96) ->
owns(n2w 88:word 64)(w2n bs+80-88) ->
(forall b len,scan_high_arrays msg item b len ->owns b len) ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept owns s t ->
state_frame w=state_frame t ->top_state w hp owns bs tx arr old others ->
merged_cache start t bs arr packet.
Proof.
intros Low Floor Before End Work W Data Gap Early High Dom Byte Keep Frame Top.
destruct Top as(Hw & A & Cap & Bs & Ts & Bl & Tr & Rd & Gr & ND & Ap & Bounds & _ & _ & _ & OB & OT).
assert(H:heap_ptr_at t hp).
{ change(heap_ptr_at(state_frame t)hp);rewrite <-Frame;exact Hw. }
assert(New:scan_cache_data t ws bs pl msg (scan_high_arrays msg item) item).
{ refine(scan_cache_data_kept s t ws bs pl msg _ item Low Dom Byte _ _ Data).
- intros p k a J;exact(Keep p k a(High p k J)).
- intros a L U;apply(Keep _ _ a Early);unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(scan_cache_data_ready t ws bs pl msg _ item hp New W
ltac:(pose proof(Bounds bs 80 OB);lia)
(fun p k J=>proj2(proj2(Bounds p k(High p k J)))))as Cache.
destruct New as(_ & Placed & _ & _ & _ & _ & Loc & _).
split.
- exists hp,ws,item;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Loc b len Seg)as[(_ & L)|Late];[now left|right;split;[lia|]].
apply(represented_rows_frame w t bs _ (eq_sym Frame)).
intros top xs Bind Ready r I c k Sg.
assert(E:xs=old).
{ refine(reusable_bound_rows_agree w top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(fresh_instance_is_reusable w top q (Ready q Iq)).
- intros q Iq;exact(fresh_instance_is_reusable w hp q (Rd q Iq)). }
subst xs;exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len c k(High b len(conj Seg Late))Sg).
- intros h world q P (Name & (_ & Slot0) & _ & _ & R0) b len Seg Cell.
destruct Cache as(_ & (_ & Slot) & _ & _ & R).
rewrite W in Name;injection Name as <-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(reusable_address_unique t hp h item q (fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ R0)Addr).
subst q;unfold contained_word in Cell;rewrite frame_slot_offset in Cell by lia.
destruct(Loc b len Seg)as[(_ & L)|Late];[lia|].
specialize(Gap b len(conj Seg Late));unfold segment_apart in Gap;lia.
Qed.
End Qz2baa.

Module Qz2bab.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.


Import Qz2b66 Qz2b8a Qz1554 Qz14f3 Qz25eb.

(* Reuse the merge's protected-interval argument at one cache segment. *)
Lemma cache_interval_catalog (s:S) bs pl rows n bo arr tx log buf cell dir floor packet bytes ws item c k:
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
cache_read_layout s dir ->live_cache s ws item ->instance_segments item c k ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor c k.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & _)
(top & ps & rs & zs & ix & D & N & R & Gap) Live Seg.
assert(top=hp)by(pose proof(proj1 D)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A);subst top.
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ R)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in N;now injection N. }
subst ix.
assert(Sub:forall v,necessary_record s hp dir v ->records v)by(intros v V;exact(V _ _ _ Dir)).
assert(Shrink:forall p len,catalog_protected_region parts records zones p len ->
catalog_protected_region parts (necessary_record s hp dir) zones p len).
{ intros p len(C & A & Z);split;[exact C|split].
- intros v V;exact(A v(Sub v V)).
- intros v j q l V;exact(Z v j q l(Sub v V)). }
exists hp,parts,(necessary_record s hp dir),zones,old,fresh,index.
split;[exact H|split;[exact(minimize_directory _ _ _ _ _ _ Dir)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len (Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+ intros b len P;exact(Shrink b len (Safe b len P)).
+ split.
* destruct Floor as(L & A & Z);split;[exact L|split].
-- intros ad V;exact(A ad(Sub ad V)).
-- intros ad j b len V;exact(Z ad j b len(Sub ad V)).
* split;[exact Bound|split].
-- destruct Regions as(C & A & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ A)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;intros b len P;refine(Gap ws item Live b len _ c k Seg).
++ left;exact(necessary_piece _ _ _ _ _ _ _ _ _ _ D P).
++ now right.
Qed.


Lemma layout_from_intervals (s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws msg X item:
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data s ws bs pl msg X item ->
(forall c k,scan_high_arrays msg item c k ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor c k) ->
cache_read_layout s dir.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _ & _ & _ & Floor & _)
Low Above W Data Frames.
exists hp,parts,(necessary_record s hp dir),zones,index.
refine(conj (minimize_directory _ _ _ _ _ _ Dir)(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(scan_item_identity s ws bs pl msg X item W Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High].
- right;destruct Read as[P|I].
+ pose proof Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Lists Floor b len (necessary_piece _ _ _ _ _ _ _ _ _ _ Dir P));lia.
+ pose proof(instance_span s hp index b len Ready I);lia.
- destruct(Frames c k (conj Seg High))as(top & ps & rs & zs & _ & _ & ix & Ptr & D & _ & _ & _ & _ & _ & N & _ & _ & R & _ & _ & _ & _ & _ & _ & Gap & GapI).
assert(top=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Read as[P|I].
+ exact(Gap b len(necessary_piece _ _ _ _ _ _ _ _ _ _ D P)).
+ assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ R)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in N;now injection N. }
subst ix;exact(GapI b len I).
Qed.
End Qz2bab.

Module Qz2bac.
Import Qz1a20.
Import Qz2b91 Qz2b8f.
Import Qz2ba6 Qz2b93.
Import Qz2b68.
Import Qz2b97 Qz2b96 Qz2ba9 Qz21b1.
Import Qz1437.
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

Import Qz19b1 Qz1175 Qz1edc Qz2a19 Qz1822 Qz9ec.

Import Qz2a9b Qz1a8d Qz15e6 Qz211a Qz2a9c Qz19ae.

Import Qz2a9d Qz1a91 Qz2a9e Qz26ba Qz1a52 Qz161.

Import Qz2a9f Qz2aa0 Qzf0b Qz171d Qz1a40 Qzd78 Qz162.

Import Qz2a8d Qz266e Qz1a11 Qz1a27 Qz2671 Qzefa Qz9f7 Qz2aa4 Qz2a54 Qz1a3f Qz26b7 Qz50 Qz46 Qz2a74.

(* Transport the builder result across the nullary merge call. *)
Import Qz1654.
Import Qz2b88 Qz15bd Qzd6b Qzd68 Qzd62 Qz1599 Qz19b6.
Import Qz2b89.
Import Qz1158.
Import Qz2baa Qz2ba1 Qz26ac Qz25eb Qz2693 Qz179f Qz2f5 Qz9ae Qz12f9.
Import Qz175c Qz436 Qz2bab Qz2b8a Qz1cba Qz2692 Qz1554.
Import Qz2b8c Qz2b90 Qz2b8b Qz268e Qz26f8.
Theorem builder_merge_catalog (initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n msg+176<=w2n packet ->mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)en ->
state_frame en=state_frame next ->evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame t=state_frame z ->
(exists Z,indexed_storage_loop_state next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
initial_scan_cache next bs pl tx msg fence first (cache_off_sources Z sources) /\
storage_iterator_rows next hp0 sources Z /\storage_iterator_directory next tx hp0 outer sources /\
account_scan_workspace next bs tx buf arr msg owns Z /\stable_source_rows next bs tx sources /\
builder_storage_peer_facts next bs bo buf(storage_iterator_segments sources)) ->
builder_rows_carry b bs bo arr tx buf lo next ->
(forall a,contained_word tx 72 a ->memory next a=memory b a) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
transaction_fields_after_record b tx ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
96<=w2n stop-w2n packet ->
(forall bw,gas_cell next bs 32=panSem.Word bw ->root_known_empty next bw) ->
w2n packet+96<=dimword 64 ->w2n buf+64<=w2n tx ->builder_cache_layout next dir /\scan_headers next msg /\storage_cache_layout next bs ->
((forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->witness_cache_after_workspaces initial ws) ->
merged_cache initial t bs arr packet /\exists directory,builder_cache_layout t directory /\storage_cache_header t bs /\(packet_cache_registry t bs arr packet /\pending_archive t bs arr packet buf) /\(forall world q,live_cache t world q ->cache_buffer_order bs buf q)) /\
rows_at_base t bs arr /\owns_kept(merge_gap bs arr)next t /\
(linked_block_index en bs ->linked_block_index z bs) /\
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z /\
forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a ->memory z a=memory en a.
Proof.
intros owns Room M At E Run Exit (X & Loop & (Lpl & ws0 & item & W0 & Data & Runtime) & R & D & W & St & Peer) (Protected & Rows & _) Tx Order Front Low Before Fit K L T Fields Floor Pair Late SizePacket Empty Limit BufEnd ((Layout & Zones) & Headers & Storage).
pose proof(indexed_storage_loop_frame next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp & os & fs & ws & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame b en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I).
transitivity(gas_cell next tx(record_offset spec));[exact(f_equal(fun x=>gas_cell x tx(record_offset spec))E)|].
unfold gas_cell;apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,gas_cell en bs 32=panSem.Word bw ->root_known_empty en bw).
{ change(forall bw,gas_cell(state_frame en)bs 32=panSem.Word bw ->root_known_empty(state_frame en)bw);now rewrite E. }
pose proof(scan_packet_gap next bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X Loop)as Pkt.
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & High).
assert(Away:forall r,List.In r sources ->table_bytes r=32 ->apart_from(scan_high_arrays msg item)r).
{ intros r I Wd p k c l J Seg.
destruct(proj2(High p k J)c l(ex_intro _ r(conj I(conj Wd Seg))))as[AwayL|AwayR];[now right|now left]. }
destruct(merge_registered_catalog initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (scan_high_arrays msg item)
Room M At (proj1 En) (account_workspace_frame next en bs tx buf arr msg owns X E W)
(stable_source_frame next en bs tx sources E St)(builder_storage_peer_frame next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame next en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot next en tx hp0 outer sources D(storage_outer_snapshot_frame next next en tx E(storage_outer_snapshot_start next tx))Ts)
(storage_iterator_rows_frame next en hp0 sources X E R) Floor Pair EmptyEn Run
(runtime_tables_frame next en bs tx msg fence first _ E Runtime) Away)as(Intervals & (region & Inc & Keep & End) & Final & Words & IndexResult & CatalogResult & Carry & IxTrace & Early).
assert(Extended:forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a ->memory z a=memory en a).
{ intros a [Lo|Old];[|exact(Early a Old)].
refine(Keep (n2w 88)(w2n bs+80-88)a (Inc _ _ (or_intror(or_introl(conj eq_refl eq_refl)))) _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(conj IndexResult(conj CatalogResult Extended))as Route.
split.
{ intros Work.
destruct End as(w & h & old & others & Fw & Top).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Wt:FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws0)).
{ rewrite(f_equal (@globals 64 HostMemory.HostMemory)Exit:globals t=globals z).
rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws)(function_body guestFn_merge_tx_into_block,en)
(path_code _ _ (proj1 M) _ _ At) ltac:(vm_compute;reflexivity) _ _ Run).
cbn[snd];rewrite(f_equal (@globals 64 HostMemory.HostMemory)E:globals en=globals next);exact W0. }
pose proof(proj1(proj1 En))as(h0 & os0 & fs0 & ws1 & _ & _ & _ & BT0 & TF0 & FM0 & _).
split.
2:{ exists dir;
pose proof(registered_scan_packet_view en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 En)))as Begin.
pose proof(scan_data_extend next ws0 bs pl msg _ _ item Data(fun p k J _=>J))as Small.
pose proof Runtime as(hCache & os1 & fs1 & warm & Ptr & A & Cap & Bl & Tl & Fm & Mf & Fh & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Live:live_cache next ws0 item).
{ exists hCache;split;[exact Ptr|split;[exact A|split;[exact Cap|split]]].
- pose proof(proj1(Work _ Wt))as Bound;change(w2n sponge_frontier)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(scan_cache_data_ready next ws0 bs pl msg _ item hCache Small W0 ltac:(lia)
(fun p k J=>proj2(proj2(Bounds p k J)))). }
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws0)).
{ rewrite <-(f_equal (@globals 64 HostMemory.HostMemory)Exit:globals t=globals z);exact Wt. }
assert(DataZ:scan_cache_data z ws0 bs pl msg (scan_high_arrays msg item) item).
{ refine(scan_cache_data_kept next z ws0 bs pl msg _ item Lpl
(eq_trans Dom(f_equal (@memaddrs 64 HostMemory.HostMemory)E))
(eq_trans Byte(f_equal (@be 64 HostMemory.HostMemory)E)) _ _ Small).
+ intros p k a J C;exact(eq_trans(Keep p k a(Inc _ _(or_intror(or_intror J)))C)(f_equal(fun x=>memory x a)E)).
+ intros a L0 U;transitivity(memory en a);[|exact(f_equal(fun x=>memory x a)E)].
apply(Keep _ _ a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
}
assert(LiveZ:live_cache z ws0 item).
{ pose proof Top as(Hz & AlignZ & CapZ & _ & _ & _ & _ & _ & _ & _ & _ & BoundsZ & _ & _ & _ & OBz & _).
exists h;split;[change(heap_ptr_at(state_frame z)h);rewrite <-Fw;exact Hz|].
refine(conj AlignZ(conj CapZ(conj _ _))).
- pose proof(proj1(Work _ Wt))as Bound;change(w2n sponge_frontier)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(scan_cache_data_ready z ws0 bs pl msg _ item h DataZ Wz
ltac:(pose proof(BoundsZ bs 80 OBz);lia)
(fun p k J=>proj2(proj2(BoundsZ p k(Inc _ _(or_intror(or_intror J))))))). }
split;[|split;[|split]].
3:{ destruct(beacon_packet_registry initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (scan_high_arrays msg item)
Room M At (proj1 En) (account_workspace_frame next en bs tx buf arr msg owns X E W)
(stable_source_frame next en bs tx sources E St)(builder_storage_peer_frame next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame next en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot next en tx hp0 outer sources D(storage_outer_snapshot_frame next next en tx E(storage_outer_snapshot_start next tx))Ts)
(storage_iterator_rows_frame next en hp0 sources X E R) Floor Pair EmptyEn Run
(runtime_tables_frame next en bs tx msg fence first _ E Runtime) Away SizePacket Late)
as(regHp & regRows & regPeers & regOwn & RegTop & RegLow & RegPacket & RegMore & Frontier & Registry).
split.
2:{ intros sys top Htop Mark MarkIx NameSys Grow DomSys ByteSys Write world q Q.
pose proof(live_cache_same z t ws0 item LiveZ (f_equal (@memory_globals HostMemory.HostMemory)Exit)
(f_equal (@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal (@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
assert(Hreg:heap_ptr_at t regHp).
{ change(heap_ptr_at(state_frame t)regHp);rewrite Exit;exact(proj1 RegTop). }
unfold heap_ptr_at in Hreg,Htop;rewrite Hreg in Htop;injection Htop as <-.
pose proof(merge_storage_identity initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At (proj1 En) (account_workspace_frame next en bs tx buf arr msg owns X E W)
(stable_source_frame next en bs tx sources E St)(builder_storage_peer_frame next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame next en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot next en tx hp0 outer sources D(storage_outer_snapshot_frame next next en tx E(storage_outer_snapshot_start next tx))Ts)
(storage_iterator_rows_frame next en hp0 sources X E R) Floor Pair EmptyEn Run
(storage_index_protected_frame next en bs tx buf arr E Protected)
(scan_headers_frame next en msg E Headers))as Identity.
pose proof(scan_data_extend next ws0 bs pl msg _ X item Data(fun p k J _ =>proj1(High p k J)))as CacheX.
destruct(archive_after_mark next en z t sys bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X ws0 item regHp regOwn regRows regPeers
Loop W CacheX Storage E Identity Exit Mark RegTop RegPacket ltac:(lia) Frontier Grow
(eq_trans DomSys(f_equal (@memaddrs 64 HostMemory.HostMemory)Exit))
(fun a Bound Ne=>eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)))
as(Floors & registry & regions & hpA & _ & _ & Archive).
split;[exists pl,registry,regions;exact Archive|].
exists initial,next,en,z,sys,ret,pl,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,ws0,regHp.
cbv zeta.
do 28(split;[assumption|]).
split;[reflexivity|split;[exact(proj1 RegTop)|]].
split.
{ exact(builder_index_origin_trans next en sys (builder_index_origin_frame next en E)
(builder_index_origin_trans en z sys IxTrace
(builder_index_origin_trans z t sys (builder_index_origin_frame z t Exit) MarkIx))). }
split;[exact Storage|split;[exact Headers|split]].
{ exact(same_storage_trans next en sys (same_storage_frame next en E)
(same_storage_trans en z sys Identity
(same_storage_trans z t sys (same_storage_frame z t Exit) Mark))). }
split.
{ rewrite NameSys.
change(FLOOKUP(globals(state_frame t))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite Exit.
pose proof CatalogResult as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & NameAfter & _) & _).
exact NameAfter. }
split.
- intros p HeapOld;split;[exact(Floors p HeapOld)|].
destruct Frontier as(bound & _ & MaxOld & Age).
refine(N.le_trans _ _ _ _ MaxOld);apply Age.
change(heap_ptr_at(state_frame en)p);now rewrite E.
- refine(conj Grow(conj (eq_trans DomSys(f_equal (@memaddrs 64 HostMemory.HostMemory)Exit))
(conj (eq_trans ByteSys(f_equal (@be 64 HostMemory.HostMemory)Exit)) _))).
intros a Bound Ne;exact(eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)). }
refine(packet_cache_from_merge t z regHp regRows regPeers regOwn tx ws0 item bs pl arr msg packet
Exit _ _ RegTop RegLow RegPacket RegMore Registry).
- exact(live_cache_same z t ws0 item LiveZ (f_equal (@memory_globals HostMemory.HostMemory)Exit)
(f_equal (@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal (@be 64 HostMemory.HostMemory)Exit)).
- destruct DataZ as(_ & _ & _ & _ & _ & _ & Loc & _);exact Loc. }
3:{ intros world q Q.
pose proof(live_cache_same z t ws0 item LiveZ (f_equal (@memory_globals HostMemory.HostMemory)Exit)
(f_equal (@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal (@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
exact(scan_buffer_order z ws0 bs pl msg _ item buf ltac:(lia) DataZ). }
2:{ apply(storage_cache_header_frame z t bs Exit).
refine(merge_storage_header initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At (proj1 En) (account_workspace_frame next en bs tx buf arr msg owns X E W)
(stable_source_frame next en bs tx sources E St)(builder_storage_peer_frame next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame next en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot next en tx hp0 outer sources D(storage_outer_snapshot_frame next next en tx E(storage_outer_snapshot_start next tx))Ts)
(storage_iterator_rows_frame next en hp0 sources X E R) Floor Pair EmptyEn Run
(storage_index_protected_frame next en bs tx buf arr E Protected)
(scan_headers_frame next en msg E Headers) (storage_cache_layout_same next en bs E Storage)
ws0 item _ LiveZ).
exact(live_cache_same next en ws0 item Live (f_equal (@memory_globals HostMemory.HostMemory)E)
(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)). }
apply(builder_layout_same z t dir Exit);split.
2:{ exact(merge_zone_frame next z dir ws0 item (fun area R0=>Carry area(carries_frame next en dir E area R0)) Live LiveZ Zones). }
destruct Route as(_ & (_ & FinalCatalog) & _).
refine(layout_from_intervals z bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)
ws0 msg (scan_high_arrays msg item) item FinalCatalog Order Front Wz DataZ _).
intros c k J;apply(Intervals c k J (proj2 J)).
exact(cache_interval_catalog en bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) ws0 item c k
(proj2 Begin)(layout_same next en dir E Layout)
(live_cache_same next en ws0 item Live (f_equal (@memory_globals HostMemory.HostMemory)E)
(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)) (proj1 J)). }
refine(merge_cache_post initial next t w bs pl msg tx arr h old others region ws0 item packet
Lpl ltac:(lia) ltac:(lia) Limit (Work _ Wt) Wt
(scan_data_extend next ws0 bs pl msg _ _ item Data(fun p k J _=>J))
(fun p k J=>Pkt p k(proj1(High p k J))) (Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))
(fun p k J=>Inc p k(or_intror(or_intror J))) _ _ _ (eq_trans Fw(eq_sym Exit)) Top).
- exact(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Exit)(eq_trans Dom(f_equal (@memaddrs 64 HostMemory.HostMemory)E))).
- exact(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Exit)(eq_trans Byte(f_equal (@be 64 HostMemory.HostMemory)E))).
- intros p k a J C;exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Keep p k a J C)(f_equal(fun x=>memory x a)E))). }
split;[exact(represented_rows_frame z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End Qz2bac.

Module Qz2bad.
Import Qz2b91.
Import Qz2b93.
Import Qz2b97 Qz1cba.
Import Qz26ac Qz2640.
Import Qz26ab Qz2692 Qz25eb Qz46 Qz1654.
Import Qz2694 Qz19fe.
Import Qz2658 Qz13e5 Qz1.
Import Qz268e Qz26f8 Qz19a2.
Import Qz2a38 Qz19b6 Qz2a37 Qz15bd Qz516.
Import Qz1a11.
Import Qz1a0b.
Import Qz1a02 Qz1a01 Qz19ff.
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
Import Qz19b3 Qz2a3a Qz19f6 Qzd6c Qzd6b Qzdb Qzd62 Qzd68 Qz1 Qz5f5 Qz146a Qz109f Qz5f6 Qz1599 Qz148f Qz19d Qz100d Qz65a Qz12dd Qz7f Qz46 Qz1513 Qz19b2 Qzdea Qz18aa Qz7e.
Import alignment.
Import Qz2a3b Qz19bb Qz18b4 Qz19b5 Qz2651 Qz150b Qz1507 Qz1505 Qz13e6 Qz13e5 Qz9e3 Qz436 Qz60f Qz9ff Qzc6c.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz2a3c Qz2a3d.
Import panLang.
Import Qz2a3e Qz1509 Qz131 Qz6f Qz2f5 Qz18d2 Qz19bb Qz18aa Qzc2d Qz6b0 Qz995 Qz993 Qzd66 Qz6af Qz889 Qzc30 Qz3e.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import Qz14fe Qz1437.
Import Qz19e2 Qz154c Qz66d Qzd6c Qz9fd Qz67b Qz162 Qzdf9.

Import Qz2a50 Qz2a51 Qz2a53 Qz1a40 Qz1a38 Qz1a11 Qz19b5 Qzf0b Qz19b6.

(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz1445.
Import Qz2a55.
Import Qz2658.
Import Qz266e Qz2a54.
Import Qz26b7.
Import Qz156d Qz22 Qz13e5 Qz437 Qz60f.
Import Qz1a3f Qz2a61.
Import list.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qz436.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import Qz3 Qz1 Qzd5c Qzd57 Qzdd9 Qz11fa Qz17 Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.
Import Qzdea Qzc30 Qz6b3 Qzd60 Qz889 Qz9f7.
Import Qz99a Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz13e6 Qz13e2.
Import Qzd68 Qzd6b ProtectedGlobal Qz2ff Qz19b8 Qz19bc Qz14e8.
Import Qz39b Qz142a Qz4c1 Qz19bd.
Import Qz15ce Qz19be Qz19c3 Qz19c2 Qz15f5 Qz164a Qz1656 Qz1653 Qz164f Qz164e Qz1652 Qz15f7 Qz15ec Qz67e Qz66d Qz1757 Qz1d Qz14f3.
Import Qz19e2 Qz2a5c Qz1651 Qz1650 Qz9dc Qz65a Qz19b5 Qz18b4 Qz19b9 Qz19b7 Qz146a Qzd62 Qz14d5 Qz175c Qz1967 Qz18aa Qz15c2 Qz15cf.
Import Qz2a5d Qz1a11 Qz2a62.
Import Qz2a68 Qz2673 Qz9ff Qz19fe.
Import Qz1614 Qz2650.
Import Qz2a67.
Import Qz2a69 Qz1a40 Qz2672 Qz266f Qzf0b Qz19b6.

Import Qz2a74 Qz2a78 Qz2a7a Qz2a77 Qz2a79 Qz19ae Qz9ec.
Import Qz2a75 Qz1a3f Qz19bb.
Import Qz26b7 Qz26ba Qz211a.


Import Qz26aa Qz2a8c Qz1445 Qz266e Qz1a22 Qz6b5 Qzd66 Qzefa Qz9fd Qzdb.
(* At the end of the account scan, the retained block-read row belongs
   to the extended group. The storage index still lies below the buffer. *)
Import Qz2a8d Qz2a8f Qz2a90 Qz2a1a Qz2a99 Qz2a9a Qz2aa5 Qz14fd Qz191e Qz25f Qz19a2 Qz155e Qz1a01 Qz1552 Qz1175 Qz161.
Import Qz15e6 Qz1a91.
Import Qz19b1 Qz1822 Qz1654 Qz46.
Import Qz2b60 Qz2b65 Qz26be Qz26bd.
Import Qz2aa6 Qz2ba2.
Import Qz2bac.
Import Qz1158.
Import Qz2baa Qz12f9.
Import Qz2b8a.
Import Qz2b8c.
Definition mark_cache_ready (start sys t:state 64 HostMemory.HostMemory) bs arr packet :=
(forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->witness_cache_after_workspaces start ws) ->
merged_cache start t bs arr packet /\exists dir,builder_cache_layout t dir /\storage_cache_header t bs /\packet_cache_registry t bs arr packet /\
forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
pending_archive t bs arr packet buf /\forall w q,live_cache t w q ->cache_buffer_order bs buf q.

Theorem protected_incorporation_rows input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address (wanted:word 64->Prop):
let seed:=first_beacon_physical_regions en dir buf packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz1d.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation en msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
storage_index_protected en bs tx buf arr ->rows_at_base en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->w2n bs+80<=w2n(block_key_address bs) ->w2n bo+72<=floor ->
let P:=fun t=>selected_live bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first (cache_safe_row tailfin) t (w2n packet+96) in
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin) ->
let bytes:=w2n stop-w2n packet in
runtime_tables_owning tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->
memaddrs en=memaddrs tailfin ->be en=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->
runtime_catalog_before en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
gas_cell en dir 24=Word(n2w 0) ->
message_warm_order tailfin msg ->
transaction_fields_after_record tailfin tx ->block_outer_empty tailfin bs ->
evaluate(system_incorporate_call,en)=(None,t) ->
exists b final hp0 outer sources,
reached system_incorporate_call en builder_incorporation_call b /\
evaluate(builder_incorporation_call,b)=(None,final) /\state_frame b=state_frame en /\
storage_iterator_directory b tx hp0 outer sources /\
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->table_bytes r=32 ->cache_safe_row tailfin r) /\
(
(wanted (pl+n2w 48)%w /\
initial_scan_cache b bs pl tx msg fence first seed /\
forall (_:exists v,registered_storage_table sources v),
scan_row_seed b bs pl msg sources /\
forall mid,reached builder_incorporation_call b storage_outer_tail mid ->
let Loop:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\storage_index_protected u bs tx buf arr) /\index_message_separation u msg) /\index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx in
(forall s X,reached storage_outer_tail mid(function_body guestFn_idx_start_storage)s ->Done s ->scan_headers s msg ->Loop X s ->account_scan_workspace s bs tx buf arr msg owns X ->protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop (read_mark_regions s t X) t ->account_scan_workspace t bs tx buf arr msg owns (read_mark_regions s t X) ->
storage_iterator_rows t hp0 sources (read_mark_regions s t X) ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (read_mark_regions s t X) sources)) ->
mark_cache_ready start sys t bs arr packet /\(linked_block_index en bs ->linked_block_index t bs) /\
rows_at_base t bs arr /\incorporation_output_words en t bs bo /\builder_rows_carry b bs bo arr tx buf lo final /\index_scan_observations b final tx wanted /\
((forall a,system_early_catalog_cells pl bo a ->wanted a) ->
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t /\
(forall a,wanted a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg
(X & Ext & RegE & Work) KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(publish_block_outer tailfin en bs tx msg fence first owns packet bytes Rt (or_intror(conj eq_refl eq_refl)) Len Packet Keep Fields0 Em0)as(Fields & Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(returning_merge_stages en t (path_code _ _ (proj1 M) _ _ At) Run)as(b & final & x & z & rv & Build & BRun & Frame & Merge & Ex & Eval & Exit & Time).
destruct(selected_driver_source_seed tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address (cache_safe_row tailfin)
Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0 & outer & sources & HeapB & WarmB & FitB & Nil & SafeRows & Floor & Pair & Dir & Rows & Inside & Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|split;[exact(fun r I B=>proj1(SafeRows r I B))|]]]]]].
intros Sites.
pose proof(reached_return_time _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(indexed_account_scan_frame en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(account_workspace_frame en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal (@globals 64 HostMemory.HostMemory)Frame).
destruct(protected_builder_step input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources (w2n hp0-w2n fence)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G) ltac:(now rewrite G)
L F I Before Hi Align (index_separation_same_frame en b msg Frame Stable) Words U P (N.le_trans _ _ _ Cut Ct)
(storage_index_protected_frame en b bs tx buf arr Frame Cb)(represented_rows_frame en b bs _ Frame Rb) BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor (block_empty_frame en b bs Frame Em) Dir Rows Inside WarmB FitB Seed (account_ceiling_entry en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)
ltac:(intros q Q;unfold heap_ptr_at in Q,HeapB;rewrite HeapB in Q;injection Q as <-;lia) Sites BRun)as(Post & Link & Carry & Tx & Obs & ScanLayout).
assert(Empty:block_outer_empty final bs).
{ destruct Post as(Z & _ & _ & _ & _ & _ & St & _);exact(stable_source_empty final bs tx sources St). }

assert(FB:transaction_fields_after_record b tx).
{ change(transaction_fields_after_record(state_frame b)tx);now rewrite Frame. }
unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L.
destruct(builder_merge_catalog start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo
Packet M (reached_trans _ _ _ _ _ _ At Merge) Ex Eval Exit Post Carry Tx ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) BOend ltac:(lia) ltac:(lia) ltac:(lia) FB Floor Pair (fun r I B=>proj2(SafeRows r I B)) Len Empty ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia) Hi ScanLayout)as(Cache & Result & Gap & MergeIndex & End & Rest).
split;[|split].
{ intros WorkAt;destruct(Cache WorkAt)as(Back & tab & LayoutEnd & HeaderEnd & (Saved & Pending) & BoundEnd).
split;[exact Back|exists tab;split;[exact LayoutEnd|split;[exact HeaderEnd|split;[exact Saved|]]]].
intros other NameOther;rewrite BufKey in NameOther;injection NameOther as <-;exact(conj Pending BoundEnd). }
{ intro Index.
exact(block_index_frame z t bs Exit(MergeIndex(block_index_frame final x bs Ex(Link(block_index_frame en b bs Frame Index))))). }
split;[exact Result|split;[exact(incorporation_output_frame en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All.
split;[exact(growing_runtime_catalog_frame z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(state_frame t)a=memory(state_frame en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a (Selected a W))(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a W))).
Qed.
End Qz2bad.

Module Qz2bae.
Import Qz436.
Import Qz11fa.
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
Import Qz67b Qz162 Qz46 Qz9fd Qz1d Qz17 Qz7e Qz1.
Open Scope N_scope.
Import Qzf0b Qz1554 Qzc30 Qzd66 Qz6b5.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qz436.
Import Qz9fd Qzc30 Qz67b Qz162.
Import Qz9f7 Qz1 Qz17 Qz7e.
Import Qzdea Qzf0b Qz6b5 Qzd66 Qz6b3.
Import Base.
Import words alignment.
Import Qz1 Qz46 Qz17 Qz7e Qz67b Qz162.
Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qz9f7 Qzf0b.

Import Qz1554.
Import Qz11fa.
Import Qz269a Qz19ae.
Import Qz1553.
Import Qz29e4 Qz5f4 Qz1ad Qz60f.
(* Marking may change the packet and append a heap allocation.  Neither
   touches a block table, even when the ownership gap starts at the key. *)

Import Qzefa Qz1158 Qze58 Qz6b0 Qze55 Qzd64 Qz889 Qzd6c Qzdb.
Theorem mark_packet_index {F}(start s t:state 64 F)lower rv bs tx packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Msg Ext Own R.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & Block & _ & _ & Group & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).

destruct R as(h & item & P0 & (D & Cell) & R & W).
unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block In)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Ready & Apart).
assert(E:item=q).
{ apply(reusable_address_unique s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
assert(Off:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- assert(Slot:w2n(bs+n2w 72)%w=w2n bs+72)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
unfold gas_cell in *;rewrite Write;[exact Cell|lia|intros Eq;rewrite Eq in Slot;lia].
- apply(widen_truncate_row t hp top q (proj1 Span));apply(truncate_row_segments s t hp q R Dom Byte).
intros b len x Seg [L End].
pose proof Ready as(Base0 & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base0 Wide b len Seg)as(_ & _ & Roof).
pose proof(Apart packet _ b len Own Seg)as A.
unfold segment_apart in A;apply Write;[lia|intros ->;lia].
Qed.
End Qz2bae.

Module Qz2baf.
Import Qz2691 Qzea5 Qz891 Qz9e3 Qz19bb.
Import Qz26ac Qz2640.
Import Qz26ab Qz2692 Qz25eb Qz46 Qz1654.
Import Qz2694 Qz19fe.
Import Qz2658 Qz13e5 Qz1.
Import Qz268e Qz26f8 Qz19a2.
Import Qz5.
Import Qz19d.
Import Qz26ef Qz26f1 Qz1940 Qz158d Qz4b9.
Import Qzcdb Qz14f7.
Import Qz2a37.
Import Qz1a11.
Import Qz1a01.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz3 Qz7e Qz29d Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qzd6b Qzdb Qzd62 Qzd68 Qz1 Qz5f5 Qz146a Qz5f6 Qz1599 Qz46 Qz7e.
Import alignment.
Import Qz19bb Qz18b4 Qz13e5 Qz436 Qz60f Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import panLang.
Import Qz19bb Qzd66.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import Qz1437.
Import Qz9fd Qz67b Qz162.

Import Qz1a40 Qz1a38 Qz1a11 Qzf0b.
(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz266e.
Import Qz26b7.
Import Qz156d Qz22 Qz13e5 Qz437 Qz60f.
Import Qz1a3f.
Import list.
Import pan_commonProps.
Import Qz14f7 Qz436.
Import Qzefa Qz9fd Qz67b Qz162.
Import Qz1552 Qzd6b.
Import Qz1 Qz1a3 Qz17 Qz3 Qz7e Qzdb.
Import Qzf0b Qz6b5 Qzd66.
Import Qzd62.
Import Base.
Import words alignment.
Import Qz3 Qz1 Qz17 Qz50 Qz7e Qz67b Qz162.


Import Qzd68 Qzd6b.
Import Qz1d.
Import Qz18b4 Qz146a Qzd62.
Import Qz1a11.
Import Qz2673.


Import Qz1a40 Qzf0b.
Import Qz19ae.
Import Qz1a3f Qz19bb.
Import Qz26b7 Qz26ba Qz211a.
Import Qz266e Qz1a22 Qz6b5 Qzd66 Qzefa Qz9fd Qzdb.
Import Qz2a1a Qz191e Qz25f Qz19a2 Qz155e Qz1a01 Qz1552 Qz1175.
Import Qz15e6.
Import Qz46.
Import Qz2abb Qz2aa6 Qz2aa8 Qz5f4 Qz5f5 Qz156d Qz9ff Qz22.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The exact beacon execution fixes all four early cells and their layout.
   Only populated transaction storage requires the two writer callbacks. *)
Import Qz26ae.
Import Qz2b60 Qz2b65 Qz26be Qz26bd.
Import Qz2bad.
Import Qz7 Qz2bae Qz1158 Qz9ff Qz22 Qz26f0 Qz158f Qzdb.
Definition linked_beacon_return {F}(en returned:state 64 F) bs :=
w2n sponge_frontier<=w2n bs ->
linked_block_index en bs ->
linked_block_index returned bs.

Theorem protected_joined_incorporation input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:
let wanted:=scan_words (set_clock k s0) pl bo in
let seed:=first_beacon_physical_regions en dir buf packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached Qz1d.entry_call start beacon_call_site beacon ->has_word beacon(strlit "pl")pl ->
reached beacon_call_site beacon sys_body sys ->state_frame sys=state_frame beacon ->
has_word sys(strlit "target")target ->prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->
reached sys_body sys system_incorporate_then_mark en ->has_word en(strlit "out")packet ->
evaluate(system_incorporate_call,en)=(None,t) ->evaluate(system_mark_dec,t)=(Some(panSem.Return rv),last) ->
state_frame returned=state_frame last ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
Tables en ->
storage_index_protected en bs tx buf arr ->rows_at_base en bs arr ->
reached sys_body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
let P:=fun t=>selected_live bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first (cache_safe_row tailfin) t (w2n packet+96) in
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin) ->
let bytes:=w2n stop-w2n packet in
96<=bytes ->w2n msg+176<=w2n packet ->
runtime_catalog_before en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
gas_cell en dir 24=Word(n2w 0) ->
message_warm_order tailfin msg ->
transaction_fields_after_record tailfin tx ->block_outer_empty tailfin bs ->
exists b final hp0 outer sources,
reached system_incorporate_call en builder_incorporation_call b /\
evaluate(builder_incorporation_call,b)=(None,final) /\state_frame b=state_frame en /\
storage_iterator_directory b tx hp0 outer sources /\
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->table_bytes r=32 ->cache_safe_row tailfin r) /\
((wanted (pl+n2w 48)%w /\
initial_scan_cache b bs pl tx msg fence first seed /\
forall (_:exists v,registered_storage_table sources v),
scan_row_seed b bs pl msg sources /\
forall mid,reached builder_incorporation_call b storage_outer_tail mid ->
let Loop:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\storage_index_protected u bs tx buf arr) /\index_message_separation u msg) /\index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx in
(forall s X,reached storage_outer_tail mid(function_body guestFn_idx_start_storage)s ->Done s ->scan_headers s msg ->Loop X s ->account_scan_workspace s bs tx buf arr msg owns X ->protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop (read_mark_regions s t X) t ->account_scan_workspace t bs tx buf arr msg owns (read_mark_regions s t X) ->
storage_iterator_rows t hp0 sources (read_mark_regions s t X) ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (read_mark_regions s t X) sources)) ->
mark_cache_ready start sys t bs arr packet /\joined_incorporation sys returned rv bs pl rows n bo arr cell /\linked_beacon_return en returned bs /\(forall a,wanted a ->memory t a=memory en a)).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal
Run Cut Tail Name Inc Mark Last U P Init Cb Rb
After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair)as Prior.
destruct(system_incorporation_packet_floor input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet
D Out Site U P Cut Run Prior Cell Tail Name)as(Early & _).
destruct(publish_packet_keep input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)
as(a2 & f2 & c2 & b2 & p2 & A2 & T2 & B2 & O2 & D2 & E2 & K2 & G2).
destruct(publish_keep_transfer sys after tailfin en a2 f2 b2 child c2 packet p2
(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Out Site))
After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom & Byte & Keep & Keys).
(* Publication changes only the reserved output area. Apply the same frame
    backwards to recover the driver-side tables from the scan entry. *)
assert(Rt:runtime_tables_owning tailfin bs tx msg fence first owns).
{ destruct Init as(X & _ & ((TablesE & _) & _) & _).
pose proof TablesE as(_ & _ & _ & _ & _ & _ & _ & BL0 & TL0 & MF0 & _).
refine(publish_runtime_tables en tailfin bs tx msg fence first owns packet bytes TablesE
(or_intror(conj eq_refl eq_refl)) Len ltac:(lia) ltac:(lia) Packet
ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia) _ _ _ (eq_sym Dom) (eq_sym Byte)
(fun a Outside=>eq_sym(Keep a Outside))).
all: symmetry;apply Keys;cbn;tauto. }
assert(Stable:index_message_separation en msg /\w2n dir<=w2n buf).
{ destruct Init as(X & _ & ((TablesE & Catalog) & Span & _) & _).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:message_warm_order en msg).
{ refine(message_warm_order_frame tailfin en msg ltac:(lia) _ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold contained_word in Within;rewrite frame_slot_offset in Within by lia;lia. }
exact(early_index_message_separation en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE (proj1 W)(proj2 W)).
- destruct Catalog as(h & parts & records & zones & old & fresh & index & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & ix & Nix & _ & Ready & _) & _).
pose proof(Span h ix H Nix Ready(table_address ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable & DirBuf).
assert(Here:reached sys_body sys system_incorporate_call en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(reached_return_time _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(first_beacon_index_fields input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target
D Beacon Local First Frame ltac:(lia) U P Target Here Prior Geo)as(nib & Ni & PL & BO & BOend & Fields).
assert(KB:FLOOKUP(globals en)builder_key=Some(ValWord buf)).
{ rewrite(system_builder_key_frame sys en _ (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Out Site)) Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG & _) & (idx & hp & key & j & bl & tab & _ & _ & _ & _ & _ & _ & _ & Arr & _ & BG & _ & Sp & _) & _).
rewrite BsG in BG;injection BG as <-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc & pts & rs & zs & os0 & fs0 & ix & Hc & Dir & Blocks & Trans & GroupC & StrongC & Apart & N0 & Width0 & Low0 & Ready0 & Area & Scratch0 & Spec & Floors & _);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BL & TL & MF & _).
assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields (pl+n2w 48)%w (or_introl eq_refl))))as Low.
rewrite frame_slot_offset in Low by(pose proof(w2n_lt bs);lia).
assert(Wide:forall a,wanted a ->(104<=w2n a /\w2n a+8<=floor) /\
index_scan_word owns (N.max(w2n nib+64)(w2n sponge_frontier)) bs arr buf a).
{ intros a [Old|(L & S & Nib)];[exact(Fields a Old)|].
specialize(Nib nib).
rewrite <-(initialized_system_nibble_origin input ctxt s0 k sys system_incorporate_call en D
(reached_trans _ _ _ _ _ _ Out Site) Here)in Nib.
specialize(Nib Ni).
assert(104<=w2n sponge_frontier)by(vm_compute;discriminate).
unfold index_scan_word;split;[lia|].
split;[lia|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists (n2w 88:word 64),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Selected:forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/ system_early_catalog_cells pl bo a).
{ intros a W;pose proof(proj1(Wide a W));destruct W as[H0|[H0 _]];[right;exact H0|left;lia]. }
destruct(protected_incorporation_rows input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted
D (declaration_base _ _ _ D) Out (reached_trans _ _ _ _ _ _ Site Here) ltac:(lia) DirBuf Ord ltac:(lia) PL BO BOend
(fun a W=>proj1(Wide a W)) Selected Ms Init KB Ni ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(lia) Bend Align Stable (fun a W=>proj2(Wide a W)) U P ltac:(lia) Cb Rb Arr Buf Floor
(reached_trans _ _ _ _ _ _ Out Site) Here BufKey O ltac:(lia) Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)
as(b & final & hp0 & outer & sources & Build & BRun & Fr & Dir & Nil & SafeRows & End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|split;[exact SafeRows|]]]]]].
intros Sites;destruct(End Sites)as(CacheMark & Index & Rows & Output & _ & _ & Post).
destruct(Post (fun _ W=>or_introl W))as(Catalog & Words).
split;[exact CacheMark|split].
{ exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _ (conj Journal(conj Early(conj Packet(conj _ (conj Rows(conj Output(conj (fun a H=>Words a(or_introl H)) Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia. }
split;[|exact Words].
intros Sponge Next.
assert(Visit:reached sys_body sys system_mark_dec t)by(eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:has_word t(strlit "out")packet)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Inc);exact Name).
pose proof(reached_return_time _ _ _ _ Visit)as VisitTime;rewrite Run,Mark in VisitTime;cbn[snd]in VisitTime.
assert(EntryMap:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
apply(block_index_frame last returned bs Last).
exact(mark_packet_index start t last lower rv bs tx packet stop msg fence first _ Sponge EntryMap (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Visit)) OutM Mark ltac:(lia) (proj1 Catalog) Packet
ltac:(unfold bytes in Len;lia) (or_intror(conj eq_refl eq_refl))(Index Next)).
Qed.
End Qz2baf.

Module Qz2bb0.
Import Qz1a4b Qz1a4a Qz1a49 Qz436.
Import Qz2691 Qzea5 Qz891 Qz9e3 Qz19bb.
Import Qz26ac Qz2640.
Import Qz26ab Qz2692 Qz25eb Qz46 Qz1654.
Import Qz2694 Qz19fe Qz1a01.
Import Qz2658 Qz1.
Import Qz268e Qz26f8 Qz19a2.
Import Qzfad.
Import Qz1f57.
Import Qz13d3.
Import Qz113c.
Import Qz197c.
Import Qz2060 Qz2016.
Import Qz1979 Qz29da.
Import Qz1a42 Qz1a33 Qz166d Qz2f5 Qz13e5 Qz13e7.
Import Qz1a45.
Import Qz2b5f.
Import Qz1a44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd68 Qzd77 Qzd62 Qzd8e Qz322 Qz60f Qz29d Qz5f5 Qz4b9 Qzdb Qz2a3 Qz1 Qzd8a Qz50 Qz5 Qz3 Qz7e Qz1d.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1932.
Import Qz26e1 Qz2a3 Qz322.
Import Qz194f Qz1760.
Import Qz29da Qz191e Qz1c5 Qz1bf Qz25f Qz454 Qz1971.
Import Qz5.
Import Qz1940 Qz4b9.
Import Qzcdb.
Import Qz2a37.
Import Qz1a11.
Import Qz1a01.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf0b Qz1d Qz50 Qz3 Qz7e Qz29d.
Open Scope N_scope.
Import Qzd6b Qzdb Qzd62 Qzd68 Qz1 Qz5f5 Qz146a Qz5f6 Qz1599 Qz7e.
Import alignment.
Import Qz19bb Qz18b4 Qz60f.
Import panLang.
Import Qz19bb.
Import Qz1437.
Import Qz162.

Import Qz1a40 Qz1a38 Qz1a11 Qzf0b.
(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz266e.
Import Qz26b7.
Import Qz156d Qz60f.
Import Qz1a3f.
Import list.
Import pan_commonProps.

Import Qz162.
Import Qz1552 Qzd6b.
Import Qz1 Qz3 Qz7e Qzdb.
Import Qzf0b.
Import Qzd62.
Import Base.
Import words alignment.
Import Qz3 Qz1 Qz50 Qz7e Qz162.


Import Qzd68 Qzd6b.
Import Qz1d.
Import Qz18b4 Qz146a Qzd62.
Import Qz1a11.
Import Qz2673.


Import Qz1a40 Qzf0b.
Import Qz19ae.
Import Qz1a3f Qz19bb.
Import Qz26b7 Qz26ba Qz211a.
Import Qz266e Qzdb.
Import Qz2a1a Qz191e Qz25f Qz19a2 Qz1a01 Qz1552 Qz1175.
Import Qz15e6.
Import Qz2aa8 Qz5f4 Qz5f5 Qz156d.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz2a0 Qz2ab9 Qz2abd.
(* The exact first system call chooses the builder input and the actual
   exit branch. In the raised arm no storage writer premise is required. *)
Import Qz1980 Qz2a1d Qz19d Qz1f54 Qzce4 Qz112b Qz2abe Qz14f7 Qz436 Qz1d Qz1a3 Qz2ff.
Import Qz22 Qz1992 Qz1911 Qz1985 Qz1a41 Qz9ff.
Import Qz2ac1 Qz437 Qz166c Qz2abc Qz26ef Qz26f1 Qz19b1 Qz889 Qz6b0 Qz46 Qz67b.
Import Qz2ac2 Qz166d Qz1a31.
Import Qz2ab4.
Import Qz2b60 Qz2b65 Qz26be Qz26bd.
Import Qz9fd Qz2baf Qz25f Qz17 Qz50.
Theorem protected_beacon_cases input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site beacon ->
has_word beacon(strlit "pl")pl ->system_call_entry beacon_args beacon sys ->
reached Qz1d.entry_call start sys_body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog beacon bo arr pl rows n bs cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before mark last packet tx log buf dir floor fence first target stop address,
empty_rollback_fields after tx log address /\fresh_keep_h sys after tx /\
has_word after(strlit "msg")msg /\message_warm_order after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached sys_body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached sys_body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_call,before)=(None,mark) /\evaluate(system_mark_dec,mark)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let wanted:=scan_words start pl bo in
let FrameOK:=slab_kept dir buf sys before \/system_message_requirements start sys lower dir buf in
let Shared:=(FrameOK \/slab_kept dir buf sys tailfin) /\rows_at_base tailfin bs arr /\block_outer_empty tailfin bs in
let Common:=Shared /\message_warm_order tailfin msg in
let Inv:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
let Goal:=Qz2bad.mark_cache_ready start sys mark bs arr packet /\joined_incorporation sys fin rv bs pl rows n bo arr cell /\linked_beacon_return before fin bs /\(forall a,wanted a ->memory mark a=memory before a) in
(exists launch launched head endrun ret,
reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
quiet_system_message launch child /\active_child launch child /\message_tables_owning launch bs tx msg fence first owns /\
reached process_launch_tail launch driver head /\evaluate(driver,head)=(Some(panSem.Return ret),endrun) /\
state_frame tailfin=state_frame endrun /\launch_rollback_seed head tx log address /\
message_tables_owning head bs tx msg fence first owns /\Inv head /\(driver_stack_placed head /\(forall ev,active_child head ev ->placed_frame_buffer head ev) /\root_operand_placement head /\((forall ev,active_child head ev ->len_aligned head ev) /\beacon_packet_fields head) /\(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg)) /\head_orders msg tx head /\initial_mark_links head tx /\lower<=clock endrun /\
(forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)) /\
let Live:=beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
((forall x y,reached driver head frame_finish_select x ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->lower<=clock y ->finish_origin head x y ->~simple_root_finish x ->Inv x ->driver_stack_placed x ->
driver_orders bs pl bo msg tx head x ->Live x ->((Inv y /\driver_orders bs pl bo msg tx head y) /\beacon_returned bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) y) /\(has_word y(strlit "go")(n2w 0) \/driver_stack_placed y /\Live y)) ->
(forall x y (op:word 8),reached driver head frame_dispatch_call x ->
eval x frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at x op ->evaluate(frame_dispatch_call,x)=(None,y) ->
lower<=clock y ->Inv x ->driver_stack_placed x ->driver_orders bs pl bo msg tx head x ->Live x ->(Inv y /\driver_orders bs pl bo msg tx head y) /\driver_stack_placed y /\(~rollback_priced_dispatch x ->Live y)) ->
Inv tailfin /\Inv before /\head_orders msg tx tailfin /\prepared_early sys lower pl bo /\
(forall a,driver_input_word head bs pl bo a ->memory endrun a=memory head a) /\

beacon_returned bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) tailfin) /\
((exists ep fin0,mapped ep /\selected_live bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (cache_safe_row tailfin) ep (w2n packet+96) /\evaluate(root_finish,ep)=(None,fin0) /\state_frame tailfin=state_frame fin0) ->
Inv tailfin ->Inv before ->Common ->
transaction_fields_after_record tailfin tx ->
exists b final hp0 outer sources,
reached system_incorporate_call before builder_incorporation_call b /\
evaluate(builder_incorporation_call,b)=(None,final) /\state_frame b=state_frame before /\
storage_iterator_directory b tx hp0 outer sources /\
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->table_bytes r=32 ->cache_safe_row tailfin r) /\
((wanted (pl+n2w 48)%w /\
initial_scan_cache b bs pl tx msg fence first (first_beacon_physical_regions before dir buf packet) /\
forall (_:exists v,registered_storage_table sources v),
scan_row_seed b bs pl msg sources /\
forall mid,reached builder_incorporation_call b storage_outer_tail mid ->
let Loop:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\storage_index_protected u bs tx buf arr) /\index_message_separation u msg) /\index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx in
(forall s X,reached storage_outer_tail mid(function_body guestFn_idx_start_storage)s ->Done s ->scan_headers s msg ->Loop X s ->account_scan_workspace s bs tx buf arr msg owns X ->protected_payload mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop (read_mark_regions s t X) t ->account_scan_workspace t bs tx buf arr msg owns (read_mark_regions s t X) ->
storage_iterator_rows t hp0 sources (read_mark_regions s t X) ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (read_mark_regions s t X) sources)) ->
Goal))).
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_caller_pair input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)
as(First & Frame & Pair).
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(returning_system_target_local sys fin rv (path_code _ _ C0 _ _ Root) Run)as(ptr & Operand).
destruct(system_output_operand input ctxt s0 k sys lower ptr D Root Operand Cut U P)
as(out & si & pl' & bs' & hp & _ & _ & Out & Site & _).
destruct(first_beacon_seed_cases input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon First Frame Out Site U P Time Run Pair Cell)
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address &
AF & TA & MsgA & WarmA & Journal & At & Child & Tail & Name & Both & End & Clock & Target & Geo & Packet & Span96 & Publish & TxKeep & Branch).
assert(Len:96<=w2n stop-w2n packet)by lia.
rewrite system_incorporate_shape in Both.
destruct(returning_sequence system_incorporate_call system_mark_dec _ _ _ eq_refl Both)as(mark & Inc & Mark).
exists after,tailfin,child,msg,before,mark,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
split;[exact Journal|split;[exact At|split;[exact Child|]]].
split;[exact Tail|split;[exact Name|split;[exact Inc|split;[exact Mark|]]]].
split;[exact End|split;[exact Clock|split;[exact Target|split;[exact Geo|]]]].
split;[exact Packet|split;[exact Span96|]].
intros owns wanted FrameOK Shared Common Inv Goal.
destruct(publish_packet_keep input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)
as(a2 & f2 & c2 & b2 & p2 & A2 & T2 & B2 & O2 & D2 & E2 & K2 & G2).
destruct(publish_keep_transfer sys after tailfin before a2 f2 b2 child c2 packet p2 (path_code _ _ C0 _ _ Root)
At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom & Byte & Keep & Keys).
assert(Build:Inv before ->FrameOK ->
gas_cell before dir 24=Word(n2w 0) /\slab_joint (fun _ _=>False) buf dir buf before /\named_builder_indices_apart before).
{ intros (_ & (hpB & parts & recs & zones & os & fs & ix & _ & (_ & Acc & _) & _) & _) Ok.
exact(beacon_slab_frame input ctxt s0 k beacon sys before fin rv lower dir buf
D Beacon Entry Root U P Time Run Tail (system_builder_key _ _ _ _ _ _ Geo) Acc Ok). }
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(InitScan:Inv before ->transaction_fields_after_record tailfin tx ->message_warm_order tailfin msg ->
gas_cell before dir 24=Word(n2w 0) ->slab_joint (fun _ _=>False) buf dir buf before ->named_builder_indices_apart before ->
let X:=first_beacon_physical_regions before dir buf packet in
indexed_account_scan_state before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
account_scan_workspace before bs tx buf arr msg owns X).
{ intros Published Fields Warm Zero Slab Pairs.
pose proof(proj1 Published)as(_ & _ & _ & _ & _ & _ & _ & _ & TF & _).
assert(Bs:88<=w2n bs)by(pose proof Prior as((_ & PlLow & Lo & _) & _);lia).
apply(paired_scan_entry sys before bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns
Published Pairs Geo Bs (or_intror(conj eq_refl eq_refl)) Len Packet);[| |exact Zero|exact Slab].
- apply(transaction_field_floor_frame tailfin before tx Fields).
intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply TxKeep;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
- pose proof(w2n_lt stop).
refine(message_warm_order_frame tailfin before msg ltac:(lia) _ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold contained_word in Within;rewrite frame_slot_offset in Within by lia;lia. }
destruct Branch as(launch & launched & head & endrun & ret & Visit & Launch & Quiet & Active & Group & Head & Drive & E & Seed & Joint & Placed & Orders & Marks & _).
pose proof(beacon_runtime_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Joint)as Initial.
exists launch,launched,head,endrun,ret.
split;[exact Visit|split;[exact Launch|split;[exact Quiet|split;[exact Active|split;[exact Group|]]]]].
split;[exact Head|split;[exact Drive|split;[exact E|split;[exact Seed|split;[exact(proj1 Joint)|split;[exact Initial|]]]]]].
assert(EndTime:lower<=clock endrun).
{ pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Child in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Visit Head))as R.
rewrite Child,Drive in R;cbn[snd]in R;lia. }
split;[exact Placed|split;[exact Orders|split;[exact Marks|split;[exact EndTime|]]]].
assert(Low:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Sp;lia).
pose proof(beacon_packet_init bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) head owns
(proj1 Joint)(fun _ _ W=>or_introl W)Low Seed)as Packets.
split;[exact Packets|].
intros Live;split.
{ intros Done Step.
assert(B80:w2n bs+80<=w2n log)by exact(system_bs_before_log input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log
D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_ & Addr & AfterLog & _).
assert(LS:Live head).
{ destruct(Packets child)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as Seen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(placed_beacon_driver_joint head endrun ret lower bs pl rows n bo arr tx log buf cell dir floor
msg fence first owns address (w2n packet+96) (driver_orders bs pl bo msg tx head) Low B80 AfterLog Addr LS (fun _ _ W=>or_introl W)
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Seen)) Initial (conj Orders (fun _ _=>eq_refl)) (proj1 Placed)
(driver_orders_memory bs pl bo msg tx head)
(fun x y hp _ _ H Keep G=>driver_orders_low head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Keep (proj1 G))
Done Step Drive EndTime)as((EndInv & EndOrders & Early) & Returned).
pose proof(beacon_runtime_frame endrun tailfin bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E EndInv)as Final.
assert(Cs:code sys=guest_table)by exact(path_code _ _ C0 _ _ Root).
assert(Kt:keeps_key(builder_index_name true)after_builder_name process_child_tail=true)by(vm_compute;reflexivity).
assert(St:FLOOKUP(globals before)(builder_index_name true)=FLOOKUP(globals tailfin)(builder_index_name true)).
{ rewrite(proj1(system_reached_builder_globals sys before _ Cs Tail)).
rewrite(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(process_child_tail,after)(path_code _ _ Cs _ _ At)Kt _ _ Child).
symmetry;exact(proj1(system_reached_builder_globals sys after _ Cs At)). }
assert(Mt:mapped tailfin)by exact(mapped_preserved _ _ _ _ Child (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) At)).
pose proof(beacon_publish_runtime tailfin before bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
Mt Final Packet (or_intror(conj eq_refl eq_refl)) Len Dom Byte Keep Keys St)as Published.
split;[exact Final|split;[exact Published|split;[exact(orders_memory msg tx endrun tailfin (f_equal (@memory _ _) E) EndOrders)|]]].
split;[|split;[exact Early|];exact(beacon_returned_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) endrun tailfin E Returned)].
exact(beacon_driver_early input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv head endrun ret
D Beacon First Frame Out Site U P Time Run (prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair) Cell Seen Drive (fun a W=>Early a(or_introl W))). }
intros Result Final Pub ((SlabCase & Rows & Em) & Warm) Fields.
pose proof(beacon_publish_rows tailfin before bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(proj1 Final)(proj1(proj2 Final)) Packet (or_intror(conj eq_refl eq_refl)) Dom Byte
ltac:(intros h H a _ Ap;apply Keep;intros i I E0;subst a;pose proof(w2n_lt stop);rewrite frame_slot_offset in Ap by lia;lia) Rows)as Rb.
assert(Ok:FrameOK).
{ destruct SlabCase as[Ok|Old];[exact Ok|left].
pose proof(proj1 Final)as(_ & _ & _ & _ & _ & _ & _ & _ & TxEnd & Fence & _).
pose proof(w2n_lt stop);pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
intros a Lo Hi;rewrite Keep;[exact(Old a Lo Hi)|].
intros i I E0;subst a;rewrite frame_slot_offset in Hi by lia;lia. }
destruct(Build Pub Ok)as(Zero & Slab & Pairs).
pose proof(InitScan Pub Fields Warm Zero Slab Pairs)as Scan.
destruct Pub as(_ & Cat & (Cb & _)).
exact(protected_joined_incorporation input ctxt s0 k out beacon sys before mark tailfin last fin after
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower first (n2w 0) address target rv child
D Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Time Tail Name Inc Mark End U P
(ex_intro _ _ (conj (fun _ _ I=>I) Scan)) Cb Rb At Child (or_intror (or_intror Result)) Len Packet Cat Zero Warm Fields Em).
Qed.
End Qz2bb0.

Module Qz2bb1.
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
Import Qz2a0 Qz2692 Qz25eb Qz13e6 Qz13e2 Qz145c Qz13e5 Qz3 Qz19fe Qz1 Qz68d Qz191 Qz17 Qz1458 Qz2ff Qz7e Qz50 Qzc2c Qz5 Qz49 Qz67b Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Qz2693 ProtectedGlobal.
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Local Definition complete p:=forall s t rv,reached index_body en p s ->
has_word s(strlit "addr")addr ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->(globals t=globals s /\cache_scratch_frame buf s t) \/index_exit en buf t rv.

Local Lemma complete_key p q:index_key_piece p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & Put & Tail).
destruct(builder_key_piece_frame s u buf p Piece(proj1 Ms)K Fit Put)as(Loc & Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))
ltac:(unfold has_word;rewrite Loc;exact A) ltac:(unfold has_word;rewrite Loc;exact K) Tail)as[(Global & D & B & Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom & _ & Byte & _).
split.
- rewrite Global;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s u _ (proj1 Ms) Put).
destruct Piece as[->|[->| ->]];reflexivity.
- split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.

Local Lemma complete_lookup retshape args g e:
complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(builder_read_bind true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(function_body guestFn_htab_get).
pose proof(get_return_frame(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
split;[exact(f_equal (@globals 64 F)E)|].
exact(conj(f_equal (@memaddrs 64 F)E)(conj(f_equal (@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(builder_after_getter true index_body en pre last addr buf rv(proj1 M)Visit
ltac:(unfold has_word;rewrite Loc by discriminate;exact A)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Body)
as(g0 & mid0 & u & z & val0 & _ & _ & _ & _ & AtU & _ & KB & Alloc & Ez & Cz & _).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.

Theorem scan_completed_global t rv:
has_word en(strlit "addr")addr ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
(globals t=globals en /\cache_scratch_frame buf en t) \/index_exit en buf t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
change(FLOOKUP(globals en)builder_key=Some x)in Read;rewrite Key in Read;injection Read as <-.
assert(Ex:state_frame t=state_frame last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q);
[|destruct(P st last rv Visit ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])
ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]) Tail)as[(Global & D & B & Keep)|(u & z & Au & Ku & Ev & Ez & Cz)]] end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold index_key_piece;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj Global(conj D(conj B Keep))).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.
End Qz2bb1.

Module Qz2bb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz14be Qz1430 Qz14f3 Qz14e8 Qz1429 Qz14d5 Qz67b Qz17 Qz162 Qz14e7.
Open Scope N_scope.

(* All the new protected pieces come from the same heap increment.
   Leave the directory untouched on a short increment. *)
Lemma protect_increment {F}(s t:state 64 F)h top dir parts records zones
(old next:word 64->N->Prop):
catalog_directory s h dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
heap_ptr_at t top ->w2n h<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,directory_read_piece s h dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall p k,old p k ->catalog_protected_region parts records zones p k) ->
(forall p k,next p k ->old p k \/ (w2n h<=w2n p /\24<=k /\w2n p+k<=w2n top)) ->
exists more,directory_growth h parts records zones more records zones /\
catalog_directory t top dir more records zones /\
forall p k,next p k ->catalog_protected_region more records zones p k.
Proof.
intros Cat M D B Pt Grow Name Keep Prev Origin.
destruct(N.le_gt_cases(w2n h+24)(w2n top))as[Large|Small].
- exists(with_builder_region parts h top);split.
+ split;[intros b l P;now left|split;[intros ad R;now left|intros b l R;now left]].
+ split;[exact(catalog_directory_piece_frame s t h top dir parts _ records zones Cat M D B Pt Grow
(or_intror(conj eq_refl Large))Name Keep)|].
intros p k J;destruct(Origin p k J)as[Old|(Low & Wide & End)].
* destruct(Prev p k Old)as((b & l & P & A) & Rest).
split;[exists b,l;split;[now left|exact A]|exact Rest].
* destruct Cat as(_ & _ & _ & Fit & _ & Lists).
destruct Lists as[_ Rows _ _ _ Limit].
split;[exists h,(w2n top-w2n h);split;[right;auto|lia]|split].
-- intros ad R;destruct(Rows ad R)as(b & l & S & U & V).
pose proof(Fit b l S);left;lia.
-- intros ad j b l R Z;pose proof(Limit ad j b l R Z);left;lia.
- exists parts;split;[apply directory_growth_refl|split].
+ exact(catalog_directory_piece_frame s t h top dir parts _ records zones Cat M D B Pt Grow
(or_introl eq_refl)Name Keep).
+ intros p k J;destruct(Origin p k J)as[Old|(Low & Wide & End)];[exact(Prev p k Old)|lia].
Qed.
End Qz2bb2.

Module Qz2bb3.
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
Import Qzefa Qz6b0 Qz9fa.

Import Qz1967 Qz67b Qz1654.
Lemma reserve_runtime_growth {F}(s t:state 64 F)bs tx msg fence first hp stop (owns X:word 64->N->Prop)
(oldParts next:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/oldParts b n) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->owns_kept X s t ->
(forall p k,next p k ->oldParts p k \/ (88<=w2n p /\24<=k /\w2n hp<=w2n p /\w2n p+k<=w2n stop)) ->
runtime_tables_owning t bs tx msg fence first(fun b n=>owns b n \/next b n).
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
intros Stop Al Span BG TG Dom Byte Cover Kept Origin.
assert(Small:reusable_instance_group s hp owns((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd & Gap).
split;[exact Rd|intros u k b n J;exact(Gap u k b n(or_introl J))]. }
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp old fresh warm Ptr Block Tx Warm Small a C)as(p & l & J & W);exact(Kept p l a J W). }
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
* split;[|split;[exact Unique|]].
-- pose proof(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte
(fun r b len a I Seg W=>Keep a (or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg W))))))))))as After.
split;[|exact(proj2 After)];intros r I;destruct(proj1 After r I)as(Rd & Gap).
split;[exact Rd|intros p k q l [J|J] S].
++ exact(Gap p k q l(or_introl J)S).
++ destruct(Origin p k J)as[Prev|(_ & _ & Low & _)].
** exact(Gap p k q l(or_intror Prev)S).
** destruct(proj1(proj1 Gr r I))as(Base & _ & Wide & Live).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide q l S).
right;lia.
-- intros b len [J|J].
++ pose proof(Bounds b len(or_introl J));lia.
++ destruct(Origin b len J)as[Old|New];[pose proof(Bounds b len(or_intror Old))|];lia.
Qed.
End Qz2bb3.

Module Qz2bb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2b63 Qz26f2 Qz2640 Qz1a22 Qz211a Qz26a7 Qz18b3 Qz26aa.

Import Qz2bb2 Qz2bb3 Qz19d3 Qz14e7 Qz2682 Qz1654 Qz1967 Qz4b Qz17 Qz192b Qz9f7 Qz1444 Qzefa.
Import list.

Definition reserve_reads {F}(s:state 64 F)dir (X Y:word 64->N->Prop) h parts records zones:=
(forall b n,directory_read_piece s h dir parts records zones b n ->X b n) /\
(forall p k,Y p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->apart_from Y ix.

Lemma reserve_scan_growth {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) h top (X old next:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reg:=fun u (Y:word 64->N->Prop) extra=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first(fun b k=>owns b k \/Y b k)extra in
mapped s ->Reg s old (reserve_reads s dir X old) ->
heap_ptr_at s h ->heap_ptr_at t top ->aligned 3 top ->w2n h<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
(forall p k,next p k ->old p k \/ (88<=w2n p /\24<=k /\w2n h<=w2n p /\w2n p+k<=w2n top)) ->
Reg t next(fun hp ps rs zs=>(forall p k,next p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready t hp ix ->apart_from next ix).
Proof.
intros owns Reg M (Rt & Catalog) H P Al Span Cover Ic Names D B Keep Origin.
split.
- exact(reserve_runtime_growth s t bs tx msg fence first h top owns X old next Rt H P Al Span
(Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl)))D B Cover Keep Origin).
- assert(Pre:registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(reserve_reads s dir X old)).
{ split;[exact(runtime_subset s bs tx msg fence first _ _ Rt(fun _ _ J=>or_introl J))|exact Catalog]. }
destruct Catalog as(hp & a & r & z & os & fs & index & Ptr & _ & _ & _ & _ & _ & _ & Name & _ & _ & Rd & _).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
refine(proj2(registered_scan_transports_witness s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first h top X _
(fun hp ps rs zs=>(forall p k,next p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready t hp ix ->apart_from next ix)
M Pre H P Al Span Cover _ Ic Names D B Keep)).
intros parts records zones o f (Read & Prot & Gap) Dir _ _ _ _.
destruct(protect_increment s t h top dir parts records zones old next Dir M D B P(proj1 Span)
(Names _ (or_intror(or_intror(or_introl eq_refl)))) (fun p l J a=>Keep p l a(Read p l J)) Prot
ltac:(intros p k J;destruct(Origin p k J)as[O|N0];[now left|right;lia]))as(more & Growth & Cat & Safe).
exists more,records,zones;split;[exact Growth|split;[exact Cat|split;[exact Safe|]]].
intros ix N0 R.
rewrite Names,Name in N0 by(cbn;tauto);injection N0 as Eq.
assert(After:instance_ready t top index).
{ pose proof Rd as(Base & W & Wide & Live).
refine(conj Base(conj W(conj Wide _))).
refine(table_contents_frame s t h top _ _ _ (table_lanes index)_ Live(proj1 Span)W eq_refl D B _).
intros b len x J;exact(Keep b len x(Ic index Name Rd b len J)). }
assert(index=ix)by(exact(reusable_address_unique t top top index ix(fresh_instance_is_reusable t top index After)(fresh_instance_is_reusable t top ix R)Eq)).
subst ix;intros p k q l J S;destruct(Origin p k J)as[Old|(_ & _ & Low & _)].
+ exact(Gap index Name Rd p k q l Old S).
+ right;exact(N.le_trans _ _ _ (ready_below s h index Rd q l S)Low).
Qed.
End Qz2bb4.

Module Qz2bb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2676 Qz1f39 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz14e7 Qzd68 Qzefa Qz19b6 Qz18bb Qz1553 Qzdea Qz67b Qz9fd Qz1654 Qz1657 Qz162 Qz1444.
Open Scope N_scope.
Import alignment.

Import Qz2682 Qz2bb4 Qz1967.
Theorem reserved_scan_reads {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Y:=reserved_pieces msg st item in
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(reserve_reads s dir X Y) /\storage_index_live s h buf X /\apart_from X item /\apart_from(instance_segments st)item).
Proof.
intros L PL B O A K F0 H (Named & Size & Live & Loc & Gap & Order & Runtime & hp & parts & records & zones & old & fresh & index &
Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Shield & Clear) & Last).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns Y.
pose proof(runtime_table_restriction s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top & os & fs & ws & P & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
assert(top=h)by(unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst top.
set(X:=scan_read_regions s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->segment_apart b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low & Tx0 & Msg & Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart in *;lia.
- destruct(Shield p k J)as(Cov & Rec & Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_pieces_apart s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold segment_apart in *;lia.
- pose proof(Clear ix N R p k b len J I);unfold segment_apart in *;lia.
- assert(oo=os)by(apply(reusable_bound_rows_agree s h h bs _ _ _ B0 Block);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(reusable_bound_rows_agree s h h tx _ _ _ T0 Tx);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(reusable_bound_rows_agree s h h msg _ _ _ W0 Warm);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold segment_apart in *;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k [C|(-> & ->)] Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP & EndP)|High].
+ assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(reusable_address_unique s h h index ix(fresh_instance_is_reusable s h index Ready)(fresh_instance_is_reusable s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart;lia.
* pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_read_piece_floor s h dir parts records zones floor Cat Floor b len D);right;lia.
* pose proof(ready_segments_above s h index R b len I);right;lia.
* pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq & _ & Wq & Rq).
pose proof(reusable_table_contents_segments s h _ _ _ _ Rq Bq Wq b len S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+ exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.

Lemma reserve_read_pack {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Y:=reserved_pieces msg st item in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
exists X,registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(reserve_reads s dir X Y) /\
storage_index_live s h buf X /\apart_from X item /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\w2n pl<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H R.
destruct(scan_region_frame s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H
(reserved_scan_reads s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H R))
as(X & (Reg & Live & Gap & _) & Bounds & Cover & _ & Ic & _).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End Qz2bb5.

Module Qz2bb6.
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
Import Qzd6b Qz2686 Qz13e7 Qz13e6 Qzd62 Qz319 Qz3 Qz2f5 Qz437 Qzd68 Qz436 Qz22 Qz43d Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz50 Qzc77 Qz1a3 Qz67b Qz9fd Qz1d Qz13d8 Qz1aa0 Qz1454 Qz162 Qz4b.
Open Scope N_scope.

Import Qz1f31 Qz12f9 Qz1655 Qz2643 Qz2692 Qz25eb Qz20fc Qz19fe Qz9f7 Qz1f39 Qzc31.

Import Qz2bb5 Qz2bb4 Qz2682 Qz2693 Qz26f5 Qz2687 Qz1654.

Theorem reserved_miss input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
scan_cache_data s ws bs pl msg X item ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
scan_reservation t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next /\
witness_storage_cache t top ws next /\scan_cache_data t ws bs pl msg (read_mark_regions s t X) next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in SB;lia).
destruct(reserve_read_pack s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)
as(Y & Reg & _ & Away & Bounds & Cover & Ic).
destruct Res as(Named & Size & Live & Loc & Gap & Order & _).
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & Tx & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(scan_data_extend s ws bs pl msg X (scan_high_arrays msg item) item Data(fun p l J _=>J))as Exact.
destruct(scan_miss_index input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia) ltac:(lia) Bs ltac:(lia) ltac:(lia) Named (Live hp H)
ltac:(intros p l J;pose proof(proj1(Order p l(or_introl J)));lia)
Work Ready Exact Gap Run Time)as(top & next & P & Al' & Span & Name' & Live' & Gap' & WC & DM).
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|].
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(scan_data_extend t ws bs pl msg _ _ next DM _).
intros p l _ [J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_ & _ & _ & _ & _ & _ & Loc' & Origin).
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold heap_ptr_at in Pt,P;rewrite P in Pt;injection Pt as <-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+ intros p l [J|J];[exact(Order p l(or_introl J))|].
destruct(Origin p l J)as[Old|(_ & _ & From & _)].
* exact(Order p l(or_intror Old)).
* pose proof(From hp H);unfold segment_apart;lia.
+ assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(reserve_scan_growth s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y
(reserved_pieces msg st item)(reserved_pieces msg st next)Ms Reg H P Al' Span Cover Ic _ D Byte _ _).
* intros key In;pose proof ProofBatch0104.Qz2687.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
* pose proof(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q & E);destruct(Bounds p l J)as(F & W & End & Front & _).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time].
* intros p l [J|J];[left;now left|].
destruct(Origin p l J)as[Old|(Q & W & From & To)];[left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End Qz2bb6.

Module Qz2bb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2b63 Qz26f2 Qz2640 Qz1a22 Qz211a Qz26a7 Qz18b3 Qz26aa.

Import Qz2bb2 Qz2bb3 Qz19d3 Qz14e7 Qz2682 Qz1654 Qz1967 Qz4b Qz17 Qz192b Qz9f7 Qz1444 Qzefa.
Import list.

Import Qz2bb4 Qz2bb5 Qz192a Qz13e6 Qz2ff Qz1 Qz1a3 Qzd5f Qz1d Qz7e Qz2f5 Qz19bd Qz19fe Qzc31.
Import SourceSemantics.
Open Scope N_scope.

Theorem reserved_allocation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) h ws st item ret:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial (index_record_alloc true) s ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
sourceBase<=w2n h ->aligned 3 buf ->has_word s(strlit "kb")buf ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
witness_storage_cache s h ws item ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->
exists next,scan_reservation t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(reserve_read_pack s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)
as(X & Reg & (ix & Name & Width & R & Gap) & _ & Bounds & Cover & Ic).
destruct Res as(Nst & Size & Live & Loc & Apart & Order & _).
assert(ix=st)by(apply(reusable_address_unique s h h ix st(fresh_instance_is_reusable s h ix R)(fresh_instance_is_reusable s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp & _ & _ & _ & H0 & Al & Max & _ & Tx & FM & MF & FH & _).
assert(hp=h)by(unfold heap_ptr_at in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:placed_index_live st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(placed_index_allocation initial (index_record_alloc true) s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))
ltac:(lia) ltac:(lia) Align Low st s t ret(reached_root _ _)KB Entry Run)
as((top & next & Ptr & Atop & Span & Named & SizeN & Ready & _ & Addr & Orig) & Kept).
assert(Origin:forall p k,instance_segments next p k ->instance_segments st p k \/
(88<=w2n p /\24<=k /\w2n h<=w2n p /\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(read_mark_relocated_segments s t h top (instance_segments st)st next H Ptr Ready Addr Orig
(fun _ _ S=>S)p k Seg)as[J|(J & Wide & From & To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold heap_ptr_at in P,Ptr;rewrite Ptr in P;injection P as <-;exact Ready.
- split;[exact Loc|split].
+ intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
* exact(Apart p k q l J S).
* destruct Cache as(_ & _ & _ & _ & Rd);right;exact(N.le_trans _ _ _ (ready_below s h item Rd q l S) Fresh).
+ split.
* intros p k [Seg|J];[|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
-- exact(Order p k(or_introl J)).
-- unfold segment_apart;lia.
* destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(reserve_scan_growth s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X
(reserved_pieces msg st item)(reserved_pieces msg next item)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qz19bd.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k [Seg|J];[|left;now right].
destruct(Origin p k Seg)as[S|S];[left;now left|now right].
Qed.
End Qz2bb7.

Module Qz2bb8.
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
Import Qz2692 Qz2693 Qz26f3 Qz26f4 Qz26f5 Qz2682 Qz2685 Qz2683 Qz13e5 Qz3 Qz2f5 Qz19fe Qz1 Qz437 Qz436 Qz22 Qz2658 Qzea5 Qz17 Qz2ff Qz60f Qz13d7 Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ae Qz165e Qz1657 Qz162 Qz1830 Qzc31.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Import Qz2b60 Qz2bb1 Qz2bb6 Qz2bb7.
Theorem scan_reserve_return input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr ->
scan_reservation en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
scan_cache_data en ws bs pl msg X item ->heap_ptr_at en hp ->witness_storage_cache en hp ws item ->
w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
forall Y q,scan_cache_data t ws bs pl msg Y q ->
exists st',scan_reservation t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' q.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx R Data Ptr Cache End Work Run Y q Q.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(declaration_base _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & _);lia. }
destruct(scan_completed_global en addr buf Me ltac:(pose proof(w2n_lt msg);lia) t rv Key KB Run)
as[(Gl & Scratch)|(u & last & Hit & LocalK & Ev & E & Cl)].
- pose proof(scan_data_scratch en t ws bs pl msg X item buf L ltac:(lia) BM Data Scratch)as AtT.
pose proof(scan_data_unique t ws bs pl msg _ _ item q AtT Q)as Eq;subst q.
destruct Scratch as(Dom & Byte & Keep).
exists st;exact(scan_reservation_scratch en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
Me R ltac:(lia) K Gl Dom Byte Keep).
- pose proof(scan_data_frame t last ws bs pl msg Y q L(eq_sym E) Q)as LastData.
pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->heap_ptr_at z h ->scan_words en z bs msg item ->
scan_cache_data z ws bs pl msg X item /\witness_storage_cache z h ws item).
{ intros p z h Site H Words.
refine(scan_data_prefix en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) index_body en p z (proj1 Me) ltac:(vm_compute;reflexivity) Site)). }
destruct(reserved_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia) K ArgIx R Hit)
as[(R1 & Words)|(before & mid & val & Seen & (R1 & Words) & Mark & Exit)];
pose proof R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia);
assert(Floor:forall b len,instance_segments st b len ->w2n bs<=w2n b /\segment_apart buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl J))as(A0 & _ & _ & Away);split;[lia|exact Away]).
+ destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(scan_data_alloc start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia) BM ltac:(lia)
Align LocalK DataU CacheU Named Size (Live h H) Floor Gap Ev)as(Final & _).
pose proof(scan_data_unique last ws bs pl msg _ _ item q Final LastData)as Eq;subst q.
destruct(reserved_allocation start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv
M Base Root L PL B O A K F0 H Low Align LocalK R1 CacheU Ev)as(st' & New).
exists st';exact(scan_reservation_scratch last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item
(mapped_preserved _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia) K (f_equal (@globals 64 _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+ destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(reached_return_time _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd] in Clock.
destruct(reserved_miss input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st
D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq) ltac:(lia) Front PL B O A K F0 Bs Work CacheB DataB R1 Mark ltac:(lia))
as(top & next & P & Al' & Grow & Rmid & WC & DM).
pose proof Rmid as(Name' & _ & Ready' & _ & Gap' & _).
pose proof(Ready' top P)as Live'.
pose proof(scan_reservation_scratch mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next
(mapped_preserved _ _ _ _ Mark(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Site))) Rmid ltac:(lia) K
(f_equal (@globals 64 _)Exit)(f_equal (@memaddrs 64 _)Exit)(f_equal (@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal (@globals 64 _) Exit);rewrite <-Gu in Name'.
destruct(scan_data_alloc start u last top buf rv bs msg st ws pl (read_mark_regions before mid X) next M Base Root Pu Al' (proj2 Grow) ltac:(lia) L PL ltac:(lia) BM ltac:(lia)
Align LocalK (scan_data_frame mid u ws bs pl msg _ next L Exit DM)(witness_cache_frame_eq mid u top ws next Exit WC)
Name' Size (Qz1657.ready_frame mid u top st Exit Live') Floor Gap' Ev)as(Final & G).
pose proof(scan_data_unique last ws bs pl msg _ _ next q Final LastData)as Equal;subst q.
destruct(reserved_allocation start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv
M Base Root L PL B O A K F0 Pu ltac:(lia) Align LocalK Ru (witness_cache_frame_eq mid u top ws next Exit WC) Ev)as(st' & New).
exists st';exact(scan_reservation_scratch last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next
(mapped_preserved _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia) K (f_equal (@globals 64 _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End Qz2bb8.

Module Qz2bb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2b63 Qz26f2 Qz2640 Qz1a22 Qz211a Qz26a7 Qz18b3 Qz26aa.

Import Qz2682 Qzefa Qz1444.

(* The loop proof already recovers the registry after the index call.
   Join it with the independently transported reservation. *)
Lemma reservation_high_post {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) X sources item st:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
(forall p k,scan_high_arrays msg item p k ->forall q l,storage_iterator_segments sources q l ->segment_apart q l p k) ->
scan_high_obligations s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns (Reg & _) (Name & _ & Ready & _ & Apart & _ & Rt & hp & parts & records & zones & old & fresh & index &
H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX) Peer.
split.
- intros p k High;split.
+ intros q l [S|(h & r & Ptr & N0 & Rd & Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(reusable_address_unique s h h r st(fresh_instance_is_reusable s h r Rd)
(fresh_instance_is_reusable s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+ intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+ exact(runtime_subset s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+ apply(common_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End Qz2bb9.

Module Qz2bba.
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
Import Qzd6b Qz2692 Qz26f6 Qz2679 Qz2691 Qz268e Qz268b Qz268c Qz13e5 Qzd62 Qz266e Qz3 Qz19fe Qz1 Qzd68 Qz436 Qz2671 Qz1a3f Qz2658 Qzdfe Qz60f Qz7e Qzefa Qz5 Qz1d Qz1a11 Qz1a40 Qz211a Qz1444 Qz1830 Qzc31.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import Qz2bb8 Qz2bb9 Qz26f7 Qz2682 Qz26f2 Qz25eb Qz2693 Qz2b65.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Theorem protected_scan_step input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
storage_key_order bs tx ->aligned 3 buf ->
account_scan_workspace en bs tx buf arr msg (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(exists addr,has_word en(strlit "addr")addr /\indexed_transaction_address en tx addr) ->
storage_index_protected en bs tx buf arr ->builder_storage_peer_facts en bs bo buf(storage_iterator_segments sources) ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
scan_headers en msg ->scan_cache_data en ws bs pl msg X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
beacon_scan_body en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
scan_high_obligations en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
indexed_storage_loop_state t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop)
(read_mark_regions en t X) ->
forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
protected_payload mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(read_mark_regions en t X) sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord Align Workspace KB (addr & Key & ArgIx) Prot Peers LoopU Heads Data World Body Run Old Post mid Wmid.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X
(proj1 LoopU) Workspace ltac:(lia) ArrFloor ltac:(lia) B ltac:(pose proof(w2n_lt arr);lia))
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hp & r & ix & Named & Width & (Ix & _) & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ret & _).
pose proof(scan_data_geometry en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item World Data Body)as Geometry.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(system_scan_world input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair (proj1 Ret)World)as(End & Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n sponge_frontier)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(scan_cache_geometry_start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia) Prot Peers H Ret Geometry)as Route.
destruct(scan_reservation_seed en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia) A K LoopU Prot (fun h q P N R=>proj2(Heads h q P N R)) Route)as(st & Res).
pose proof(scan_data_loop en ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X item hp LoopU Data World H)as Cache.
pose proof(scan_data_extend en ws bs pl msg X (scan_high_arrays msg item) item Data(fun p k J _=>J))as Exact.
destruct(scan_data_return input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(scan_high_arrays msg item) ws item st addr hp rv t
D Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx Res Exact H Cache End Work Run)as(next & Result).
destruct(scan_reserve_return input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
X ws item st addr hp rv t D Sys At Time U Pair Nib Front PL B O A K ltac:(lia) Align KB Key ArgIx Res Data H Cache End Work Run _ next Result)as(st' & New).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Owned).
refine(scan_data_extend t ws bs pl msg _ _ next Result _).
intros p len _ [J|J];[left;exact(Owned p len J)|now right].
- apply(reservation_high_post t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_ & _ & Fresh & _)].
+ exact(proj1(proj1 Old p len J)q l(or_introl S)).
+ pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_ & _ & Bound & _).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End Qz2bba.

Module Qz2bbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9b5 Qzc2f Qz6b5 Qz6b0 Qz19a5 Qz2a1a Qz161 Qz19ae Qzdb Qz9ec.
Import Qz46 Qzd57 Qz166d Qz2a1b Qz67b Qz1822.
Open Scope N_scope.

(* From the end of the journal to the key buffer. The buffer itself is
   writable. The storage handle and root are earlier, in the block. *)
Definition protected_band (bs tab log buf a:word 64):Prop:=
(w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n buf) \/
a=(bs+n2w 32)%w \/a=(tab+n2w 56)%w.

Definition band_frame {F}(s t:state 64 F)bs tab log buf:=
forall a,protected_band bs tab log buf a ->memory t a=memory s a.

Lemma band_frame_trans {F}(s t u:state 64 F)bs tab log buf:
band_frame s t bs tab log buf ->band_frame t u bs tab log buf ->band_frame s u bs tab log buf.
Proof. intros A B a P;rewrite(B a P);exact(A a P). Qed.

Lemma band_outcome {F}(sys after t:state 64 F)bs tab log buf env bo dir:
w2n log+journal_bytes<=w2n env ->w2n env+8<=w2n bo ->
w2n bo+88<=w2n dir ->w2n bo+88<=w2n buf ->
slab_kept dir buf sys after ->outer_seed after bs tab ->
band_frame after t bs tab log buf ->
gas_cell t bo 24=gas_cell after bo 24 /\memory t env=memory after env /\
slab_kept dir buf sys t /\block_outer_empty t bs.
Proof.
intros L E B D Slab Root Keep.
split;[unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia|].
split;[apply Keep;left;lia|].
split.
- intros a Lo Hi;rewrite(Keep a);[exact(Slab a Lo Hi)|left;lia].
- exact(outer_seed_keep after t bs tab Root (Keep _ (or_intror(or_introl eq_refl)))
(Keep _ (or_intror(or_intror eq_refl)))).
Qed.

(* Use the existing receipt lemmas with the right endpoint at buf. *)
Definition band_end (buf:word 64):word 64:=n2w(w2n buf-128).
Lemma band_end_exact (buf:word 64):128<=w2n buf ->w2n(band_end buf)+128=w2n buf.
Proof.
intros B;unfold band_end;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia.
Qed.
Lemma band_rows_shrink {F}(s:state 64 F)bs arr buf:
w2n(block_key_address bs)<=w2n arr+128 ->w2n arr+128<=w2n buf ->
rows_at_base s bs(band_end buf) ->rows_at_base s bs arr.
Proof.
intros L H Rows hp items B R q I b n Seg.
pose proof(Rows hp items B R q I b n Seg)as A.
unfold segment_apart,receipt_region_size in *;rewrite band_end_exact in A by lia;lia.
Qed.
End Qz2bbb.

Module Qz2bbc.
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
Import Qz1a44 Qz2bbb Qz1edc Qzc30 Qz1e1f Qzefa Qz1822 Qzd77 Qzf0b Qz5 Qz67b Qz9fd Qz9ec Qz19ae Qz19af Qz1175 Qz889 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma fresh_row_above {F}(s:state 64 F)tx specs fresh:
transaction_fields_after_record s tx ->List.Forall2(represents_block_row s tx)specs fresh ->
(forall spec,List.In spec specs ->List.In spec tx_rows) ->
forall q,List.In q fresh ->w2n tx+72<=w2n(table_address q).
Proof.
intros O B;induction B as[|spec r rest rs Bind More IH];intros Sub q I;[contradiction|].
destruct I as[<-|I].
- exact(O spec _ (Sub spec(or_introl eq_refl))(proj2(proj1 Bind))).
- apply IH;[intros i J;apply Sub;right;exact J|exact I].
Qed.

Definition band_owns owns bs buf:=with_receipt_region owns(block_key_address bs)(band_end buf).
Theorem add_band_ownership {F}(s:state 64 F)bs tx msg fence first owns buf:
message_tables_owning s bs tx msg fence first owns ->head_orders msg tx s ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n buf ->w2n buf<=w2n tx ->
rows_at_base s bs(band_end buf) ->
message_tables_owning s bs tx msg fence first(band_owns owns bs buf).
Proof.
intros(h & os & fs & ws & Ptr & A & Max & B & T & Fm & M & H & Bs & Ts & O & R & W & Group & ND & Bounds)
((WA & WK) & Tx) Low Fit End Rows.
pose proof(band_end_exact buf ltac:(lia))as Eq.
exists h,os,fs,ws;repeat match goal with |- _ /\ _ =>split;[assumption|] end.
split;[|split;[exact ND|intros b len [I|[-> ->]];[exact(Bounds b len I)|unfold receipt_region_size;lia]]].
apply extend_receipt_group;[exact Group|].
assert(Warm:warm_row_floor s msg fence)by(intros i [->| ->];lia).
intros q I b len Seg.
pose proof(reusable_segment_above_address s h q b len(fresh_instance_is_reusable s h q(proj1(proj1 Group q I)))Seg)as L.
apply in_app_or in I as[J|J].
- apply in_app_or in J as[K|K].
+ assert(Go:forall r,List.In r os ->instance_ready s h r).
{ intros r Ir;assert(Ir0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
exact(proj1(proj1 Group r Ir0)). }
exact(Rows h os O Go q K b len Seg).
+ pose proof(fresh_row_above s tx _ fs Tx R(fun _ i=>i) q K).
unfold segment_apart,receipt_region_size;lia.
- pose proof(warm_row_addresses_above s msg fence ws Warm W q J).
unfold segment_apart,receipt_region_size;lia.
Qed.
End Qz2bbc.

Module Qz2bbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz45a Qz7e Qz2bbc Qz2a1b Qz2bbb Qz1a59 Qz1 Qz1bf Qz46 Qz1c5 Qz1c2 Qz17 Qz457 Qz1911 Qz1bec Qz50 Qzf0b Qz5 Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Definition band_state {F}(head:state 64 F)bs tx msg fence first owns tab log buf(x:state 64 F):=
runtime_tables_owning x bs tx msg fence first(band_owns owns bs buf) /\band_frame head x bs tab log buf.

Lemma band_state_frame {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:
state_frame y=state_frame x ->
band_state head bs tx msg fence first owns tab log buf x ->
band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros E (R & W);split;[exact(preserve_reservations_frame x y bs tx msg fence first E _ R)|].
intros a A;rewrite(f_equal (@memory _ _)E:memory y=memory x);exact(W a A).
Qed.

Section Step.
Context {F:Type}(head:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(tab log buf:word 64).
Let I:=band_state head bs tx msg fence first owns tab log buf.

Theorem band_step (x y:state 64 F):
mapped x ->driver_stack_placed x ->outer_seed head bs tab ->
w2n(block_key_address bs)<=w2n buf ->w2n buf<=w2n tx ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->I x ->
(forall mid fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,fin) ->state_frame y=state_frame fin ->I mid ->I fin) ->
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached frame_iteration (dec_clock x) frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at a op ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->I a ->I u) ->
I y.
Proof.
intros M Pl Seed Key End Run Ix Finish Dispatch.
destruct(iteration_launch_results _ _ (dec_clock x)y(proj1 M)(reached_root _ _) Run)as[(mid & fin & Visit & _ & Done & Frame & Call & Y)|(pc & u & Visit & Call & Y)].
- assert(E:state_frame y=state_frame fin)by(now rewrite Y).
exact(band_state_frame head fin y _ _ _ _ _ _ _ _ _ E
(Finish mid fin Visit Frame Done Call E(band_state_frame head x mid _ _ _ _ _ _ _ _ _ Frame Ix))).
- set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Ia:I a)by exact(band_state_frame head x a _ _ _ _ _ _ _ _ _ eq_refl Ix).
assert(E:state_frame y=state_frame u)by(now rewrite Y).
apply(band_state_frame head u y bs tx msg fence first owns tab log buf E).
destruct(frame_fetch_byte a u Call)as(op & Fetch).
destruct(classic(priced_stack_at a op))as[Test|Other];[|exact(Dispatch pc u op Visit Fetch Other Call E Ia)].
destruct Pl as(ev & rec & Fr & Low & Gap & St).
destruct Ia as(Rt & W).
split;[exact(proj1(placed_runtime a u ev rec op bs tx msg fence first _ Test Fetch M Fr Low Gap St Call Rt))|].
destruct Rt as(hp & os & fs & ws & H & _ & Max & _ & Tx & Fm & Msg & Top & _).
destruct(priced_dispatch_footprint a u ev rec hp op Test Fetch M Fr Low Gap St H Max Call)as(_ & _ & Keep).
destruct Seed as(_ & _ & Bt & Tk).
intros p A;rewrite Keep;[exact(W p A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Step.
End Qz2bbd.

Module Qz2bbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9b5 Qzc2f Qz6b5 Qz6b0 Qz19a5 Qz2a1a Qz161 Qz19ae Qzdb Qz9ec.
Import Qz46 Qzd57 Qz166d Qz2a1b Qz67b Qz1822.
Import Qz2bbb Qz1a42 Qz156d Qz1552.
Open Scope N_scope.

Lemma band_outer {F}(s t:state 64 F)bs tab log buf:
outer_seed s bs tab ->band_frame s t bs tab log buf ->outer_seed t bs tab.
Proof.
intros(Slot & Root & H) Keep;split;[|split;[|exact H]].
- unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact Slot.
- unfold root_known_empty,gas_cell;rewrite(Keep _ (or_intror(or_intror eq_refl)));exact Root.
Qed.

Lemma band_directory {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
floor<=w2n dir.
Proof.
intros(h & parts & records & zones & old & fresh & ix & _ & _ & _ & _ & _ & _ & _ &
_ & _ & _ & _ & _ & _ & _ & (Lo & _) & _);exact Lo.
Qed.

Theorem beacon_band_exit {F}(sys after t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns env tab:
system_builder_geometry sys bs tx arr buf floor ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=w2n env ->w2n env+8<=w2n bo ->
outer_seed sys bs tab ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t ->
band_frame sys after bs tab log buf ->band_frame after t bs tab log buf ->
rows_at_base t bs(band_end buf) ->
gas_cell t bo 24=gas_cell after bo 24 /\memory t env=memory after env /\
slab_kept dir buf sys t /\rows_at_base t bs arr /\block_outer_empty t bs.
Proof.
intros Geo BA Low Room Seed (_ & Cat & _) Init Keep Rows.
pose proof(band_directory _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cat)as D.
destruct Geo as[_ _ Key Buf _ _ Floor].
assert(Slab:slab_kept dir buf sys after)by(intros a A B;apply Init;left;lia).
destruct(band_outcome sys after t bs tab log buf env bo dir Low Room ltac:(lia) ltac:(lia) Slab
(band_outer _ _ _ _ _ _ Seed Init) Keep)as(O & E & S & R).
exact(conj O(conj E(conj S(conj(band_rows_shrink t bs arr buf ltac:(lia) Buf Rows)R)))).
Qed.
End Qz2bbe.

Module Qz2bbf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1ef4 Qz1a77 Qz6b5 Qz18ac Qz6b3 Qzdb Qz3 Qz1 Qz17 Qz15c4 Qzc30 Qzefa Qz1553 Qzd6c Qzf0b Qz67b Qz9fd Qzd65 Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz4b.
Import Qz1ef6.
Import Qz1ef5.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

Import Qz2a1b Qz46 Qz9ec.
Lemma split_outer_mark {F}(s:state 64 F)bs tx dst old fresh tab:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->mark_slot s bs tx dst ->
outer_seed s bs tab ->
exists front item post,old++fresh=front++item::post /\table_address item=dst /\
exists q,List.In q front /\table_address q=tab.
Proof.
intros Block Tx Mark (Slot & _).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & Eold).
destruct(row_binding_member s bs block_rows pre (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq & ((_ & Q) & _)).
change(gas_cell s bs 32=Word(table_address q))in Q.
assert(Addr:table_address q=tab)by congruence.
assert(InQ:List.In q pre)by(rewrite Eq;apply in_elt).
destruct Mark as[D|(spec & Tin & Mut & D)].
- inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
pose proof(proj2(proj1 Br))as Hit.
change(gas_cell s bs 72=Word(table_address r))in Hit.
exists(l++q::u),r,fresh;split;[rewrite <-app_assoc;reflexivity|split;[congruence|exists q;auto]].
- destruct(row_binding_member s tx _ _ spec Tx Tin)as(prefix & item & rest & E & ((_ & W) & _)).
exists(old++prefix),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|]].
exists q;split;[apply in_or_app;left;rewrite Eold;apply in_or_app;now left|exact Addr].
Qed.

Theorem mark_outer_frame {F}(s t:state 64 F)bs tx msg fence first dst key value ret tab (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
gas_cell t tab 56=gas_cell s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Supported ArgD Key Val Run Seed.
destruct(split_outer_mark s bs tx dst old fresh tab Block Tx Slot Seed)as(front & target & post & Rows & Di & q0 & Iq & Aq).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence) Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(mark_group_insert s t hp owns target (front++tail) key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Members & Keep).

split;[intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)|].
unfold gas_cell;apply(Keep tab 88).
- right;exists q0;split;[apply in_or_app;now left|left;auto].
- destruct Seed as(_ & _ & _ & End).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(block_key_address bs));lia);lia.
Qed.
End Qz2bbf.

Module Qz2bc0.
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
Import Qz993 Qzd6b Qz1a55 Qz1a77 Qz1ef8 Qz1ef5 Qz1ef7 Qz1a6b Qzd62 Qzdb Qz3 Qz1 Qzd68 Qz46 Qzd64 Qz183 Qz17 Qz19a2 Qz1aa4 Qzd63 Qz50 Qz5 Qz67b Qz9fd Qz1a40 Qz6b0 Qz1599 Qz162 Qz1175 Qz889 Qze1d.
Import Qz1ef6 Qz994 Qz1aa8.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz2bbf Qz1ef9 Qz2a1b Qz161 Qzf0b Qz22ef.
Lemma mark_keeps_outer {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop) outer:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
mark_slot s bs tx dst ->mark_key s dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs outer ->outer_seed t bs outer.
Proof.
intros B T F0 M R Slot Target D K V Run Seed.
destruct(mark_outer_frame s t bs tx msg fence first dst key value ret outer owns B T F0 M R Slot
(linked_mark_support s owns dst key Target) D K V Run Seed)as(W & E).
destruct Seed as(Name & Root & Low & High).
split;[unfold gas_cell;rewrite(W bs 80 _ B);[exact Name|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia]|].
unfold root_known_empty in *;rewrite E;auto.
Qed.
Lemma txa_seed {F}phase(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) outer name key:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
outer_seed s bs outer ->mapped s ->account_key_phase phase s tx key ->has_word s(strlit name)key ->
evaluate(mark_read_call 8 name,s)=(None,t) ->outer_seed t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(tx_read_target phase s tx key hp H A Ready)as(tab & Slot & Target).
destruct(returning_mark_read s t 8 name tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 8=Word tab)by(change(gas_cell(state_frame en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
change(outer_seed(state_frame t)bs outer);rewrite Exit.
exact(mark_keeps_outer en fin bs tx msg fence first tab key (n2w 1) ret owns outer
B Tx F0 Me (beacon_runtime_frame_only s en _ _ _ _ _ _ Entry Before)
(or_intror(ex_intro _ (Build_record_table 8 20 24 32)(conj (or_introl eq_refl)(conj (or_introl eq_refl) SlotE)))) TargetE T Key V Body
ltac:(change(outer_seed(state_frame en)bs outer);rewrite Entry;exact Seed)).
Qed.
Lemma blocka_seed {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) outer key result:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
outer_seed s bs outer ->mapped s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->outer_seed t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bs Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
change(outer_seed(state_frame t)bs outer);rewrite Exit.
exact(mark_keeps_outer en fin bs tx msg fence first tab key (n2w 1) ret owns outer
B Tx F0 Me (beacon_runtime_frame_only s en _ _ _ _ _ _ Entry Before)
(or_introl SlotE) TargetE T Key V Body
ltac:(change(outer_seed(state_frame en)bs outer);rewrite Entry;exact Seed)).
Qed.
End Qz2bc0.

Module Qz2bc1.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qz1cb5 Qz993 Qzd6b Qz2a0 Qz2bc0 Qz2bbc Qz2a1b Qz2bbb Qz2640 Qz9b7 Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qz161 Qz436 Qz46 Qz22 Qz116e Qz1158 Qz186f Qz17 Qz946 Qz1195 Qz1aa8 Qz1aa4 Qze93 Qz1aab Qz1aaa Qz1aa7 Qz1aad Qz2ff Qz60f Qzcfa Qz7e Qzf17 Qz50 Qz1822 Qz1a3 Qzdea Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz9ec Qz162 Qzde9 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma seed_frame {F} bs outer (s t:state 64 F):
state_frame t=state_frame s ->outer_seed s bs outer ->outer_seed t bs outer.
Proof. intros E Z;change(outer_seed(state_frame t)bs outer);rewrite E;exact Z. Qed.

Lemma seed_words {F}(s t:state 64 F)bs outer tx msg fence first hp owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
w2n(block_key_address bs)+64<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
outer_seed s bs outer ->outer_seed t bs outer.
Proof.
intros(h & os & fs & ws & H & _ & _ & L & T & F1 & F2 & F3 & _) P Key Words (Handle & Root & B & E).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
unfold outer_seed,root_known_empty,gas_cell in *;pose proof(w2n_lt hp).
rewrite !Words by(rewrite frame_slot_offset by lia;lia);auto.
Qed.

Theorem seed_block_lookup {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->outer_seed s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\outer_seed u bs outer) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\outer_seed t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(owning_state_frame s t _ _ _ _ _ _ Frame TablesO)(seed_frame bs outer s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(owning_state_frame s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(seed_frame bs outer s mark Entry Fz)as Fm.
assert(Tz:RM marked /\RO marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(owning_high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(owning_heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(blocka_seed mark marked bs tx msg fence first owns outer key value TmO BsR TxR MsgR Fm Mm (account_block_key_frame_k s mark bs key Entry Phase) Key Write)as Fz2.
destruct Tz as(Tz & TzO).
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(owning_state_frame marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(seed_frame bs outer marked before Next Fz2)))Read)as(Wd & WdO & WdF).
exact(conj(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(owning_state_frame done_ t _ _ _ _ _ _ Exit WdO)(seed_frame bs outer done_ t Exit WdF))).
Qed.

Local Definition optional_tail_t:=after_account_mark(function_body guestFn_get_account_optional).
Theorem seed_optional_account {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->outer_seed s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\outer_seed u bs outer) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\outer_seed t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail_t s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(owning_account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(txa_seed true s u bs tx msg fence first owns outer "addr" key TablesO BsR TxR MsgR Fz Ms Phase Addr Mark)as Fu.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(owning_state_frame u t _ _ _ _ _ _ Same RuO)(seed_frame bs outer u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(owning_state_frame u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(seed_frame bs outer u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
destruct(owning_account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(RmarkO & _).
pose proof(txa_seed false mark marked bs tx msg fence first owns outer "addr" key RmO BsR TxR MsgR Fm Mm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) AddrM MarkM)as Fmk.
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
destruct(seed_block_lookup root start marked last outer key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)as(Lm & Lo & Lf).
exact(conj(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(owning_state_frame last t _ _ _ _ _ _ Exit Lo)(seed_frame bs outer last t Exit Lf))).
Qed.

Lemma witness_outer input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop)outer:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
w2n(block_key_address bs)+64<=w2n tx ->returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns /\outer_seed u bs outer).
Proof.
intros D start Root U P Run Low Sponge P88 KeyGap en last v AtW(Rm & Ro & Fz) Read.
destruct(witness_dual input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(seed_words en last bs outer tx msg fence first hp owns Ro H KeyGap Keep Fz).
Qed.
Theorem account_outer input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first outer(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
reached Qz1d.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
outer_seed s bs outer ->w2n(block_key_address bs)+64<=w2n tx ->returning_witness_tables root scope(fun u=>RM u /\RO u /\outer_seed u bs outer) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\outer_seed t bs outer.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Seed KeyGap Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(returning_account_frame_k input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\outer_seed u bs outer)D Root Visit(conj Tables(conj TablesO Seed))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(runtime_msg_state_frame u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(owning_state_frame u v bs tx msg fence first owns E B)(seed_frame bs outer u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C) Fr;split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(owning_heap_frame u v bs tx msg fence first owns hp next B Fr)|]].
exact(seed_words u v bs outer tx msg fence first hp owns B (table_heap_before _ _ _ _ Fr) KeyGap (fun a _ H=>table_older_words _ _ _ _ Fr a H) C).
- intros en last v At Fr Ad(A & B & C) Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(seed_optional_account root scope en last outer key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem account_band input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
runtime_tables_owning en bs tx msg fence first(band_owns region bs buf) ->
outer_seed en bs outer ->w2n(block_key_address bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning z bs tx msg fence first(band_owns region bs buf) /\
band_frame en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in *.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz & ROz & Fz).
split;[exact(runtime_subset z bs tx msg fence first owns O ROz (fun b len Own=>or_introl Own))|].
pose proof Seed as(Name & Root & Bt & Tk).
intros a [Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(block_key_address bs),(receipt_region_size (block_key_address bs)(band_end buf)).
split;[left;right;auto|unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia].
- apply Fz;split;[rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia].
- destruct(account_outer input ctxt initial k(function_body guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first outer O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka Seed ltac:(lia)
(witness_outer input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer D At U P Run Low Sponge P88 ltac:(lia))Run)
as(_ & _ & _ & Final & _).
exact(eq_trans Final(eq_sym Root)).
Qed.
End Qz2bc1.

Module Qz2bc2.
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
Import Qz993 Qz1ef5 Qz1ef6 Qz1ef7 Qz2333 Qz9b7 Qzd62 Qzdb Qz3 Qz1 Qz994 Qz183 Qz17 Qz7e Qz50 Qz2041 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz179f Qz6b0 Qz162 Qze1d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Import Qz1cb5 Qz993 Qzd6b Qz2a0 Qz2bbc Qz2a1b Qz2bbb Qz2640 Qz9b7 Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qz161 Qz436 Qz46 Qz22 Qz116e Qz1158 Qz186f Qz17 Qz946 Qz1195 Qz1aa8 Qz1aa4 Qze93 Qz1aab Qz1aaa Qz1aa7 Qz1aad Qz2ff Qz60f Qzcfa Qz7e Qzf17 Qz50 Qz1822 Qz1a3 Qzdea Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz9ec Qz162 Qzde9 Qz1cb2.

Import Qz2bc1 Qz2bc0 Qz2041.
Section Owner.
Variable outer:word 64.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>runtime_tables_owning x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:S.
Local Abbreviation P:=(fun x:S=>outer_seed x bs outer /\frozen O bs origin x).
Lemma owner_outer_set (s t en fin:S)base off key ret:
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
table_resident_key_at s base off 20 key ->
(forall tab,leaf_table_slot s base off tab ->mark_slot en bs tx tab /\has_word en(strlit "t")tab) ->
has_word en(strlit "key")key ->has_word en(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Own s /\P s ->Own t /\P t.
Proof.
intros M Entry Exit (hp & r & H & Slot & R & W & Q) Pick Key V Body (Tables & Seed & I).
destruct(Pick _ Slot)as(A & T).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Target:mark_key en(table_address r)key).
{ exists hp,r;split;[change(heap_ptr_at(state_frame en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(truncate_row_frame s en hp r Entry R)(or_intror Q))). }
destruct(mark_tables en fin bs tx msg fence first _ key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) A (linked_mark_support en O _ key Target) T Key V Body)
as(Final & Protected & _).
split;[exact(runtime_tables_frame fin t bs tx msg fence first O Exit Final)|].
split.
- apply(seed_frame bs outer fin t Exit).
exact(mark_keeps_outer en fin bs tx msg fence first _ key (n2w 1) ret O outer BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) A Target T Key V Body
(seed_frame bs outer s en Entry Seed)).
- refine(frozen_owned O bs origin s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.

Theorem resident_outer root (start s t:S)key ret:
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->RM s ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x /\P x ->RM y /\Own y /\P y) ->
Own s /\P s ->RM t /\Own t /\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first root start Map
(fun x=>Own x /\P x) _ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E (O0 & I0);split;[exact(runtime_tables_frame x y bs tx msg fence first O E O0)|].
exact(conj(seed_frame bs outer x y E (proj1 I0))(frozen_frame O bs origin x y E(proj2 I0))).
- intros x y addr (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address row)addr
(proj1 M)Ts Slot A Mark)as(en & fin & rv & T & Arg & V & Entry & Body & Exit).
refine(owner_outer_set x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_outer_set x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem resident_account_band input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at en tx 8 20 key ->table_resident_key_at en bs 72 20 key ->has_word en(strlit "addr")key ->
runtime_tables_owning en bs tx msg fence first(band_owns region bs buf) ->
outer_seed en bs outer ->w2n(block_key_address bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning z bs tx msg fence first(band_owns region bs buf) /\
band_frame en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in *.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
assert(G:w2n(block_key_address bs)+64<=w2n tx)by lia.
set(R:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning x bs tx msg fence first O /\outer_seed x bs outer /\frozen O bs en x).
assert(Post:R z).
{ refine(returning_account_frame_k input ctxt initial k (function_body guestFn_get_account) en en z ret R
D At (reached_root _ _) (conj RM(conj RO(conj Seed(fun a _=>eq_refl)))) _ _ _ _ Run).
- intros u v E(A & X & C & Y);exact(conj(runtime_msg_state_frame u v bs pl rows n bo arr tx log builder msg fence first E A)
(conj(owning_state_frame u v bs tx msg fence first O E X)(conj(seed_frame bs outer u v E C)(frozen_frame O bs en u v E Y)))).
- intros u((hp & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A & X & C & Y) Fr;split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(owning_heap_frame u v bs tx msg fence first O hp next X Fr)|split]].
+ exact(seed_words u v bs outer tx msg fence first hp O X (table_heap_before _ _ _ _ Fr) G (fun a _ H=>table_older_words _ _ _ _ Fr a H) C).
+ intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a X(table_heap_before _ _ _ _ Fr)T));exact(Y a T).
- intros u v rv Site Eq Ad (A & Rest) Opt.
refine(resident_outer outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR en
_ en u v key rv (path_mapped _ _ _ _ M At) Site A (table_resident_key_frame en u tx 8 20 key Eq Kp)
(table_resident_key_frame en u bs 72 20 key Eq Kb) (Ad key Ka) Opt _ Rest).
intros x y val W Rx Read (X & C & Y).
destruct(witness_outer input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer
D At U P Run Low Sponge P88 G x y val W (conj Rx(conj X C)) Read)as(Ay & Xy & Cy).
exact(conj Ay(conj Xy(conj Cy(proj2(proj2(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en
D At U P Run Low Sponge P88 x y val W (conj Rx(conj X Y)) Read)))))). }
destruct Post as(_ & ROz & (_ & Final & _) & Fz).
split;[exact(runtime_subset z bs tx msg fence first owns O ROz (fun b len Own=>or_introl Own))|].
pose proof Seed as(Name & Root & Bt & Tk).
intros a [Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(block_key_address bs),(receipt_region_size (block_key_address bs)(band_end buf)).
split;[left;right;auto|unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia].
- apply Fz;split;[rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End Qz2bc2.

Module Qz2bc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qz1cb5 Qz1cd0 Qz1cce Qz21c2 Qz21c4 Qz1ef0 Qz1ef2 Qz1ef1 Qz1cc4 Qz22b1 Qz2186 Qz225b Qz247f Qz242d Qz253a Qz253b Qz244c Qz2480 Qz1d6e Qzdb Qz3 Qz1cad Qz436 Qz1a85 Qz46 Qz22 Qz11f8 Qzd57 Qz1192 Qz45b Qz1c9a Qzf1e Qzf23 Qz17 Qz19b1 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz1a3 Qz5 Qz1d6a Qz1d Qz13e9 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import Qz2bbd Qz2bbe Qz2bc2 Qz2bc1 Qz2a1b Qz2bbb Qz1ef3 Qz50 Qz1a51 Qz13e8 Qz9ec.
Lemma band_low {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros(_ & _ & Bt & Tk) Gap EndBuf Dom Byte Keys Words (R & W).
split;[exact(runtime_tables_heap_frame x y bs tx msg fence first _ R Dom Byte Keys Words)|].
pose proof R as(h & _ & _ & _ & _ & _ & Hi & _ & Tx & Fm & M & Top & _).
change(w2n h<=scratchStart)in Hi.
intros a A;rewrite Words;[exact(W a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem band_self_body input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
readable_key bs tx msg fence first h target ->transaction_fields_after_record h tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
let P:=fun s=>band_state head bs tx msg fence first region tab log buf s /\
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
preserves_regions h s bs tx msg fence first /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Seed KeyGap LogBuf EndBuf P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & J0 & Ix0 & _).
refine(selfbalance_fee_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cc & Rows & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf F Cc)|].
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(regions_frame h x y _ _ _ _ _ F Rec)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx (Cc & Rows & Rec & J & Ix & a & b & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Dom Byte
(fun k I=>Keys k (in_or_app _ _ _ (or_intror I))) Words Cc)|].
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(regions_stack stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))))).
- intros en z v Site (mid & Fee & Eq) Key (Cc & Rows & Rec & J & Ix & a & b & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
destruct(account_band input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1 L) Floor target Kp Kb Key (proj1 Cc)
(band_outer head en bs tab log buf Seed (proj2 Cc)) KeyGap LogBuf EndBuf)as(New & Frame).
split;[exact(conj New(band_frame_trans head en z bs tab log buf (proj2 Cc) Frame))|].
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
destruct(resident_account_band input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1 L) Floor target Kp Kb Key (proj1 Cc)
(band_outer head en bs tab log buf Seed (proj2 Cc)) KeyGap LogBuf EndBuf)as(New & Frame).
split;[exact(conj New(band_frame_trans head en z bs tab log buf (proj2 Cc) Frame))|].
split;[exact(resident_getter_rows input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(regions_compose h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qz2bc3.

Module Qz2bc4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz21c2 Qz21c4 Qz1ef2 Qz21a1 Qz1cc4 Qz253c Qz242d Qz1ef3 Qz1d6e Qzdb Qz3 Qz436 Qz1a85 Qz1bf Qz22 Qzd57 Qz45b Qz1c9a Qzf1e Qz17 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qzef9 Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import Qz2bc3 Qz2bbd Qz2a1b Qz9ec.
Theorem band_self_dispatch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
readable_key bs tx msg fence first s target ->transaction_fields_after_record s tx ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys (function_body guestFn_op_selfbalance)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_selfbalance,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\band_state head bs tx msg fence first region tab log buf y /\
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
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Prefix)as Cache.
assert(Id:preserves_regions h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(band_self_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf
D Sys Site U V Time Floor Order Before After N Lim Ch Th (readable_key_regions bs tx msg fence first s h target RegH TK) FieldsH Seed KeyGap LogBuf EndBuf
(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))))) Run Good)as(Cy & By & _ & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y [F|(_ & Dom & Byte & Keys & _)] Words Old.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Old).
- exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Dom Byte Keys Words Old). }
refine(proj1(proj2(placed_rows_dispatch Q Keep main sys s t ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
(or_introl eq_refl) At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & C0 & B);exact(conj B(conj C0 A)).
Qed.
End Qz2bc4.

Module Qz2bc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cd4 Qz1c55 Qz1b9f Qz2bbd Qz2a1b Qz1 Qz1bf Qz46 Qz1c5 Qz1c2 Qz1702 Qz17 Qz1911 Qz7e Qz50 Qz13e8 Qz1a3 Qz5 Qz1d Qz9ec Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import SourceSemantics.
Definition band_arithmetic (op:word 64):Prop:=division_dispatch_check op=true \/ division_dispatch_check2 op=true.

Theorem band_arithmetic_dispatch input ctxt s0 k(head a out:state 64 HostMemory.HostMemory) bs tx msg fence first (owns:word 64->N->Prop) tab log buf op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
driver_stack_placed a ->outer_seed head bs tab ->w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->band_arithmetic op ->eval a frame_opcode_fetch=Some(ValWord op) ->
evaluate(frame_dispatch_call,a)=(None,out) ->
band_state head bs tx msg fence first owns tab log buf a ->band_state head bs tx msg fence first owns tab log buf out.
Proof.
intros D start Site (ev & rec & Fr & Low & Gap & St) (_ & _ & Bt & Tk) Key Before End Pfx Check Fetch Call (Rt & Old).
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof Rt as(hp & _ & _ & _ & H & _ & Hi & _ & Tx & Fm & M & Top & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n hp<=scratchStart)in Hi.
assert(Frame:(forall j,List.In j catalog_opcode_keys ->FLOOKUP(globals out)j=FLOOKUP(globals a)j) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory out p=memory a p).
{ destruct Check as[C|C].
- exact(proj2(arith_interval_dispatch input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)).
- exact(proj2(arith_interval_dispatch2 input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)). }
destruct Frame as(Keys & Keep).
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
apply(arith_runtime2 a out bs tx msg fence first _ _ (w2n ws+640) Rt Rt (or_introl Pfx) Fit);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros h Hp x X Y;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Keep x X ltac:(lia)).
- intros p A;rewrite <-(Old p A);apply Keep;destruct A as[Inside|[-> | -> ]];
try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Definition band_remaining {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
state_frame y=state_frame fin ->I mid ->I fin) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached frame_iteration (dec_clock x) frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~band_arithmetic(w2w op) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->I a ->I u).

Theorem band_remaining_step input ctxt s0 k(head x y:state 64 HostMemory.HostMemory) bs tx msg fence first (owns:word 64->N->Prop) tab log buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_iteration (dec_clock x) ->mapped x ->
driver_stack_placed x ->outer_seed head bs tab ->w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
band_state head bs tx msg fence first owns tab log buf x ->
band_remaining head x y bs tx msg fence first owns tab log buf ->
band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros D start At M Pl Seed Key Before End Pfx Run Ix (Finish & Dispatch).
apply(band_step head bs tx msg fence first owns tab log buf x y M Pl Seed ltac:(lia) End Run Ix Finish).
intros pc u op a Site Fetch NotPlaced Call E Ia.
destruct(classic(band_arithmetic(w2w op)))as[Check|Other].
- assert(Pa:driver_stack_placed a).
{ destruct Pl as(ev & rec & Fr & Lo & Gap & St);exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
exact(band_arithmetic_dispatch input ctxt s0 k head a u bs tx msg fence first owns tab log buf (w2w op)
D (reached_trans _ _ _ _ _ _ At Site) Pa Seed Key Before End Pfx Check Fetch Call Ia).
- exact(Dispatch pc u op Site Fetch NotPlaced Other Call E Ia).
Qed.
End Qz2bc5.

Module Qz2bc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bae Qz2177 Qz2bc5 Qz2bbd Qz2176 Qz25ef Qz2100 Qz2b34 Qz20c9 Qz2a1b Qz2094 Qz1a48 Qz2095 Qz217d Qz6b5 Qz6b3 Qzdb Qz3 Qz1 Qz436 Qz1bf Qz46 Qz1c5 Qz1c2 Qz17 Qz2a3 Qzdfe Qz60f Qz1911 Qz7e Qz50 Qz13e8 Qz1a3 Qz5 Qzd2f Qz1d Qz9ec Qz6b0 Qz162 Qz1c57.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import SourceSemantics.

(* All the read-only handlers may share a frame with two exceptions:
   the ancestor cache and the block storage key scratch area. *)
Lemma band_sparse {F}(head s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop)tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,heap_ptr_at s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->
sk_safe bs log a ->outside_ancestor bs a ->memory t a=memory s a) ->
band_state head bs tx msg fence first owns tab log buf s ->
band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros(_ & _ & Bt & Tk) Gap Hi End Pfx K Keys Dom Byte W (Rt & Old).
pose proof Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fm & M & Top & _).
pose proof(w2n_lt h)as Cap.
split.
- apply(tload_runtime s t bs tx msg fence first _ _ Rt Rt (or_introl Pfx) (or_introl K) ltac:(unfold storage_key_order;split;lia));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte| |].
+ intros row In;unfold gas_cell;apply(W h _ Ptr).
all: assert(Off:record_offset row+8<=56 \/record_offset row=72)
by(apply in_app_or in In as[Orig|[<-|[]]];[left;pose proof(planned_offsets 56 block_rows eq_refl row Orig);lia|right;reflexivity]).
all: unfold sk_safe,outside_ancestor;rewrite frame_slot_offset by lia;lia.
+ intros hp H a L A Safe;apply(W hp _ H);[lia|exact A|intros _ _;exact Safe|right;lia].
- intros a P;rewrite <-(Old a P);apply(W h _ Ptr).
all: unfold sk_safe,outside_ancestor;destruct P as[Inside|[-> | -> ]];try rewrite frame_slot_offset by lia;lia.
Qed.

Definition band_read {F}(s:state 64 F)(op:word 8):Prop:=
w2n op=64 \/ (read_arithmetic op \/w2n op=92) \/read_memory_code s(w2n op).

Theorem band_read_step input ctxt s0 k sys head s t lower (op:word 8) bs pl rows n bo arr tx log buf address msg fence first lo (owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
digit_workspace_before start pl ->installed_key_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
driver_stack_placed s ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
band_read s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
band_state head bs tx msg fence first owns tab log buf s ->
band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K Kind Fetch Run I.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 I)as(h & os & fs & ws & Ptr & _ & Max & Bt & Tx & Gap & Mt & Top & Bs & _).
change(w2n h<=scratchStart)in Max.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct Kind as[Hash|[Ar|MemOp]].
- unfold w2w in Fetch;rewrite Hash in Fetch.
destruct Pl as(ev & rec & Fr & Low & Ge & St).
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M (reached_trans _ _ _ _ _ _ Root Site)
ancestor_byte_checked Fetch Fr Low Ge St Bs ltac:(lia) Run)as(_ & Keys & Mem).
refine(band_sparse head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H _ Bound _ Away;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;apply Mem;auto;lia.
- destruct(beacon_read_interval input ctxt s0 k sys s t op bs pl tx msg fence first _ log
D M Root Site Ar Fetch Run Digits KeyFloor PL Key (proj1 I) Pl)as(_ & Keys & _ & _ & Mem).
refine(band_sparse head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound Safe _;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;apply Mem;auto;lia.
- destruct(layout_memory_interval input ctxt s0 k sys head s t lower (w2n op) h bs pl rows n bo arr tx log buf address msg fence first lo
D M U P Root Path At Time Fund Ptr Max Pl MemOp Fetch Run)as(_ & Keys & _ & _ & Mem).
refine(band_sparse head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound _ _;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;apply Mem;lia.
Qed.

Definition band_writers {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
state_frame y=state_frame fin ->I mid ->I fin) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached frame_iteration (dec_clock x) frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~band_arithmetic(w2w op) ->List.In(w2n op)packet_writers ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->I a ->I u).

Theorem band_writer_reduction input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo (owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
digit_workspace_before start pl ->installed_key_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
driver_stack_placed x ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
band_writers head x y bs tx msg fence first owns tab log buf ->
band_remaining head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K (Fin & Disp).
split;[exact Fin|].
intros pc u op a Site Fetch Unpriced NotArith Call E Ia.
assert(Fa:layout_funding start head a lower bs pl rows n bo arr tx log buf address msg fence first lo)by exact Fund.
destruct(classic(band_read a op))as[Kind|Other].
- assert(Pa:driver_stack_placed a).
{ destruct Pl as(ev & rec & Fr & Low & Gap & St);exists ev,rec;exact(conj Fr(conj Low(conj Gap St))). }
exact(band_read_step input ctxt s0 k sys head a u lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab
D M U P Root Path (reached_trans _ _ _ _ _ _ At Site) Time Fa Digits KeyFloor PL Sp Pa Seed Key Hi End Pfx K Kind Fetch Call Ia).
- unfold band_read in Other.
assert(Case:read_case(w2n op))by exact(pending_read_byte a op ltac:(tauto) ltac:(tauto) ltac:(tauto) Unpriced).
destruct(memory_partition a (w2n op) ltac:(tauto) Case)as[W|(_ & Bad)].
+ exact(Disp pc u op Site Fetch Unpriced NotArith W Call E Ia).
+ destruct(layout_dispatch_inputs start head a lower bs pl rows n bo arr tx log buf address msg fence first lo Fa)as(_ & _ & Safe).
contradiction(Safe _ Bad).
Qed.
End Qz2bc6.

Module Qz2bc7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz21c2 Qz1f02 Qz1a5b Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qz171c Qz16f4 Qz1a85 Qz46 Qzd57 Qzdd9 Qz260 Qz17 Qzded Qz2ff Qzd63 Qz7e Qz50 Qzefa Qz18a1 Qz1a4c Qz1e7c Qzddf Qz15f0 Qz11a1 Qz1a51 Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz6b0 Qz162 Qze55 Qze1d Qz4b.
Import Qz21c4 Qz22ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1924 Qz1edc Qzd6c Qz1617.
(* A singleton group suffices for the write footprint. This leaves even
   other table headers available as part of the older interval. *)
Lemma journal_table_older {F}(s t:state 64 F) hp tab key rv r (base limit:word 64):
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n tab ->
table_address r=tab ->truncate_row s hp r ->journal_key_region hp r key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,has_word s(strlit "value")value /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->
forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Al Hi Low Bt Bound Order A R Key T K Run.
set(X:=fun b len=>b=base /\len=w2n limit-w2n base).
assert(G:reusable_instance_group s hp X [r]).
{ split.
- intros q [<-|[]];split;[exact(proj1 R)|].
intros b len c n [-> ->] Seg;pose proof(reusable_segment_above_address s hp r c n(proj1 R)Seg)as Le;rewrite A in Le.
unfold segment_apart;lia.
- intros q u [<-|[]] [<-|[]] Ne;contradiction. }
assert(ND:List.NoDup(map table_address[r]))by(constructor;[simpl;tauto|constructor]).
destruct(group_write s t hp X [r] tab key rv r M H Al Hi G ND ltac:(intros b n [-> ->];lia)
(or_introl A) A R Key T K Run)as(_ & _ & _ & _ & _ & _ & _ & Keep & _).
intros a L U;apply(Keep base (w2n limit-w2n base) a (conj eq_refl eq_refl));unfold contained_word;lia.
Qed.

Theorem transient_journal_older {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz1d.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1d.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
88<=w2n bs ->w2n tx<=w2n tab ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->
~(w2n log<=w2n x<w2n log+journal_bytes) ->memory t x=memory s x.
Proof.
intros Ms Facts Before After Slot T K Cases Low Floor x X Lo Away.
destruct Facts as(prior & (rn & N & _ & D & _ & R & O & _) & _).
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log journal_bytes)by(left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
assert(Buf:owns (block_key_address bs) 64)by(left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1d.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(transient_undo_key en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(undo_key_at en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal (@memory _ _) Ft:memory t=memory fin).
refine(eq_trans _ (Jf x ltac:(left;lia) Away)).
exact(journal_table_older en fin next tab _ rv r bs tx (path_mapped _ _ _ _ Ms AtE)
Hen Aln (proj2 Span) Low ltac:(lia) ltac:(lia) Floor A Tr Reg Te Ke (or_intror(ex_intro _ value(conj Ve Ev))) x X Lo).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz1d.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
now rewrite Mem.
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(transient_undo_key en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(undo_key_at en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal (@memory _ _) Ft:memory t=memory fin).
refine(eq_trans _ (Jf x ltac:(left;lia) Away)).
exact(journal_table_older en fin next tab _ rv r bs tx (path_mapped _ _ _ _ Ms AtE)
Hen Aln (proj2 Span) Low ltac:(lia) ltac:(lia) Floor A Tr Reg Te Ke (or_introl Ev) x X Lo).
Qed.
End Qz2bc7.

Module Qz2bc8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz21c2 Qz21c4 Qz1d6e Qz22ef Qz1f0d Qzd62 Qz1 Qz16f2 Qz1710 Qz1a85 Qz1688 Qzd57 Qz17 Qz1242 Qz19d Qz31f Qz1e82 Qz7e Qz5 Qz1d Qz9ec Qz8c Qz12b9.
Import Qz2b27.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.


Import Qzdb Qz2bc7.
Theorem transient_tail_older {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1d.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->(forall tab,gas_cell u tx 64=Word tab ->w2n tx<=w2n tab) ->
forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->~(w2n log<=w2n x<w2n log+journal_bytes) ->memory t x=memory u x.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz7e.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.

intros Low Floor x X Lo Away.
refine(transient_journal_older start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ Low (Floor tab Slot) x X Lo Away).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qz2bc8.

Module Qz2bc9.
Import Qz1a86 Qz1eff Qz1f0e Qz1a42 Qzd62 Qzd68 Qzd63.
Import Qzd6b.
Import Qz67b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2f9 Qz464 Qz2a0 Qz1d6e Qz1f0f Qz1d96 Qz1cc0 Qz1f0d Qz101c Qzdb Qz3 Qz1 Qz16db Qz17e Qz16f4 Qz1a85 Qz46 Qz16e9 Qz16ea Qz1688 Qzd57 Qz17 Qzdfe Qz63 Qz2ff Qz1647 Qz1242 Qz7e Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz170f Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.

Import Qz2bc8.
Theorem transient_older {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
(forall tab,gas_cell e tx 64=Word tab ->w2n tx<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->
~(w2n log<=w2n x<w2n log+journal_bytes) ->
(w2n x+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n x) ->memory t x=memory e x.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk Floor So Rows Run BsLow x X Lo Away GapX.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz1688.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,gas_cell x2 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply Floor;unfold gas_cell in *;rewrite W in S by(right;lia);exact S. }
change(memory t2 x=memory e x).
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(eq_trans _ (W x GapX)).
exact(transient_tail_older start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey BsLow F2 x X Lo Away).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
change(memory t4 x=memory e x).
assert(F5:forall tab,gas_cell x5 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply F2;unfold gas_cell in *;rewrite Keep in S by lia;exact S. }
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(eq_trans _ (eq_trans(Keep x ltac:(lia))(W x GapX))).
exact(transient_tail_older start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest BsLow F5 x X Lo Away).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz2bc9.

Module Qz2bca.
Import Qzd6b Qzd68 Qzd64.
Import Qz67b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzedd Qzed7 Qz464 Qz1f13 Qz1d80 Qz1d6f Qz1d6e Qz1d95 Qz1f10 Qz1d98 Qz1d97 Qz1ba1 Qzdb Qz3 Qz2a5 Qz16f5 Qz1a85 Qz46 Qz2b2 Qze5 Qz1cb1 Qzd8a Qz1688 Qzd57 Qz45b Qz1017 Qz17 Qzdfe Qz1bdc Qz944 Qz2ff Qz945 Qz1242 Qzef9 Qz7e Qz51 Qz1233 Qz1950 Qz1a3 Qz5 Qz13ac Qz100d Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz4b.
Import Qz1f11 Qz1a86 Qz1a42 Qz13e7 Qz13e8 Qzd63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1f34 Qz2bc9 Qz2bbb Qz2a1b Qzd62.
Theorem tstore_band {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ev rec kb r outer:
let builder:=BuilderKeyBuffer buf0 in
let Guard:=fun a=>tstore_word bs pl rows n bo arr tx log builder fence first kb a \/protected_band bs outer log buf0 a in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n tx<=w2n tab) ->
outer_seed h bs outer ->w2n buf0<=w2n tx ->
startup_stack h ev rec ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
Q t /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t /\(forall a,Guard a ->memory t a=memory h a) /\startup_stack t ev rec.
Proof.
intros builder Guard Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor (_ & _ & Bt & Tk) EndBuf Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Guard a ->w2n a+8<=scratchStart)
by(intros a G;change(w2n hp<=scratchStart)in Max;destruct G as[(_ & _ & _ & b & len & Rg & Cell)|W];
[pose proof(Bnd b len Rg);unfold contained_word in Cell;lia|destruct W as[H|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]).
set(P:=fun x=>Q x /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,Guard a ->memory x a=memory h a) /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(beacon_pair_then h x y bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(startup_stack_data x y ev rec E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj (beacon_pair_frame h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj (fun _ _=>eq_refl) Live))) Run _).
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
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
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
+ refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;unfold builder in Eq;injection Eq as <-.
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(beacon_key_buffer x z bs pl rows n bo arr tx log buf0 cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Pair RM ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_introl Kgap) _ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+ split.
* intros i Hi;rewrite <-(Slot i Hi);apply Words;destruct Hi as[(A & _)|W];[exact A|].
right;destruct W as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
pose proof(reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Reached.
assert(FloorEn:forall tab,gas_cell en tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab F0;apply Floor;exact(eq_trans(eq_sym(Slot (tx+n2w 64)%w (or_introl(tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr)))))F0). }
pose proof(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)as RowsEn.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>N.le_trans _ _ _ After (FloorEn tab F0)) So RowsEn Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ exact(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_then x en z bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame x en bs pl rows n bo arr tx log builder msg fence first eq_refl) PairEn)).
+ split;[|exact End].
intros i Hi;rewrite <-(Slot i Hi).
destruct Hi as[(_ & KeyAway & Away & b0 & len & Rg & Cell)|Band].
* exact(Keep b0 len i Rg Cell Away KeyAway).
* apply(transient_older start en z bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ret
M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk) FloorEn So RowsEn Body ltac:(lia)).
all: destruct Band as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2bca.

Module Qz2bcb.
Import Qz50.
Import Qz9ec.
Import Qz19a2.
Import Qz67b.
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
Import Qz1ef3 Qz1d6e Qz1f34 Qzdb Qz3 Qz2f5 Qz160b Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz191e Qz1a85 Qz1bf Qz46 Qze5 Qz1703 Qz1ba9 Qzd57 Qz160d Qz17 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz19d Qz996 Qz7e Qz51 Qz1a3 Qz160c Qz5 Qz1d Qz6b0 Qz1175 Qz175e.
Import Qz1f11 Qz1f10.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import Qz2bca Qz2a1b Qz2bbb Qzd62.
Theorem tstore_dispatch_band input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower floor kbuf address lo items outer:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
(forall tab,gas_cell s tx 64=Word tab ->w2n tx<=w2n tab) ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed s bs outer ->w2n buf<=w2n tx ->band_frame s t bs outer log buf.
Proof.
intros builder D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run Seed EndBuf.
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
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>band_frame s y bs outer log buf).
assert(KeepTx:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords Old i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Seed as(_ & _ & Bt & Tk);change(w2n hp<=scratchStart)in Top.
destruct Offset as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Result:floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ exact(proj1(proj2 Result)). }
refine(placed_rows_dispatch Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n tx<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
assert(SeedH:outer_seed h bs outer)by(change(outer_seed(state_frame h)bs outer);rewrite Eq;exact Seed).
destruct(tstore_band start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r outer
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Lo ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F SeedH EndBuf Stack H Body Good)
as(Ry & Py & Fields & St).
split;[exact Ry|split;[|exact St]].
intros i Offset;exact(eq_trans (Fields i (or_intror Offset)) (f_equal (fun m=>m i) (f_equal (@memory 64 _) Eq:memory h=memory s))).
Qed.
End Qz2bcb.

Module Qz2bcc.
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
Import Qz2bbd Qz2640 Qz2bcb Qz2bbe Qz2bbb Qz2a1b Qz6b0 Qz2bbc.
Theorem band_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns outer:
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
outer_seed head bs outer ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first owns outer log buf s ->
band_state head bs tx msg fence first owns outer log buf t.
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
intros Seed EndBuf (Group & OldFrame).
destruct(Watch 72(or_introl eq_refl))as(_ & Regions & _).
destruct(Regions _ Group)as(more & New & Sub).
split;[exact(runtime_subset t bs tx msg fence first _ more New Sub)|].
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
exact(band_frame_trans head s t bs outer log buf OldFrame
(tstore_dispatch_band input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower first (n2w 0) address lo items outer
D M Base Root Site Cut U P After Fr Gap Lo St Floor Rows Fetch Call
(band_outer head s bs outer log buf Seed OldFrame) EndBuf)).
Qed.
End Qz2bcc.

Module Qz2bcd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bae Qz2177 Qz2bc5 Qz2bbd Qz2176 Qz25ef Qz2100 Qz2b34 Qz20c9 Qz2a1b Qz2094 Qz1a48 Qz2095 Qz217d Qz6b5 Qz6b3 Qzdb Qz3 Qz1 Qz436 Qz1bf Qz46 Qz1c5 Qz1c2 Qz17 Qz2a3 Qzdfe Qz60f Qz1911 Qz7e Qz50 Qz13e8 Qz1a3 Qz5 Qzd2f Qz1d Qz9ec Qz6b0 Qz162 Qz1c57.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import SourceSemantics.

Import BBCopy Qz2390 Qz21c2 Qz2199 Qz1cba Qz21e4 Qz20c8 Qz21c5 Qz2565 Qz2589 Qz1a44 Qz21b4 Qz21b1 Qz24dc Qz21b3 Qz2316 Qz2097 Qz1d7c Qz2064 Qz2063 Qz223c Qz21a7 Qz24c9 Qz24cf Qz2430 Qz253d Qz24e2 Qz2456 Qz24f0 Qz24e4 Qz24ed Qz2395 Qz24e8 Qz247e Qz2312 Qz24e6 Qz247c Qz22ed Qz2482 Qz1f41 Qz21ae Qz25c0 Qz25c2 Qz1f55 Qzd62 Qzdb Qz3 Qz437 Qz160b Qz2da Qz13d2 Qz1403 Qz1b19 Qz436 Qzd91 Qz1bf Qz46 Qz1c5 Qz1c2 Qzd8a Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz1bed Qz1c9a Qz17 Qz90 Qz1b00 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1175.

Import Qz2bc6 Qz2bcc Qz31c.
Import ListNotations.
Definition band_pending (done:list N) {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
state_frame y=state_frame fin ->I mid ->I fin) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached frame_iteration (dec_clock x) frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~band_arithmetic(w2w op) ->List.In(w2n op)packet_writers ->~List.In(w2n op)done ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->I a ->I u).


Theorem band_without_tstore input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock sys ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record x tx ->FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
metered_head x ->outer_seed head bs tab ->w2n buf<=w2n tx ->
band_pending [93] head x y bs tx msg fence first owns tab log buf ->
band_writers head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main Sys At U P Cut Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Seed EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Call End Ia.
destruct(N.eq_dec (w2n op) 93)as[Hit|Other].
2:{ exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn;intuition) Call End Ia). }
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(path_clock_bound _ _ _ _ Site)as H;change(clock en<=clock x-1)in H;lia).
refine(band_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After _ _ Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en Eq Live)
Fetch Call Seed EndBuf Ia).
- change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals x);exact Key.
Qed.
End Qz2bcd.

Module Qz2bce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz993 Qzd6b Qzdf9 Qz464 Qz2a0 Qz21c2 Qz3 Qz1bf9 Qz1 Qz159 Qz1d73 Qz17e Qzdf8 Qzcfe Qzd57 Qz1155 Qz17 Qz4d0 Qz63 Qz1aab Qz1aa7 Qz2ff Qz196 Qz51 Qze6e Qzcfd Qzd6c Qzf0b Qz5 Qz9ec Qz6b0 Qz162 Qz1a2 Qz889 Qz4b.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Import Qz993 Qz1a55 Qz1a77 Qz1ef5 Qz1ef7 Qz1a6b Qz1ef9 Qzdb Qz1 Qz1155 Qz17 Qz50 Qz5 Qz9fd Qz6b0 Qz162 Qze1d.

Import Qz2bbf Qz2bbe Qz2bbc Qz2a1b Qz2bbb Qz2221 Qz2640 Qz2bbd Qz1822 Qz67b Qz46.
Lemma code_mark_band {F}(s t:state 64 F)bs tx msg fence first key (O:word 64->N->Prop) outer log buf:
mapped s ->runtime_tables_owning s bs tx msg fence first O ->linked_code_cache s tx key ->has_word s(strlit "k")key ->
evaluate(mark_read_call 40 "k",s)=(None,t) ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)) ->
outer_seed s bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
band_frame s t bs outer log buf.
Proof.
intros M Before (h & item & P & Slot & Tr & Width & Bound) K Run.
pose proof Before as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst h.
set(tab:=table_address item)in *.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(read_query_phase true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(returning_mark_read s t 40 "k" tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 40=Word tab)by(change(gas_cell(state_frame en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & Ptr & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
intros B Tx Msg Band Seed Gap EndBuf.
assert(Se:outer_seed en bs outer)by(change(outer_seed(state_frame en)bs outer);rewrite Entry;exact Seed).
destruct(mark_outer_frame en fin bs tx msg fence first tab key (n2w 1) ret outer O B Tx Msg Me
(owning_state_frame s en bs tx msg fence first O Entry Before)
(or_intror(ex_intro _ (Build_record_table 40 52 56 8)(conj (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj (or_intror(or_intror(or_introl eq_refl))) SlotE)))) (linked_mark_support en O _ key TargetE) T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
intros x A0;rewrite(f_equal (@memory 64 _)Exit:memory t=memory fin),<-(f_equal (@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia.
- apply(Keep _ _ _ B);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem get_code_band {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret head region outer stop:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs outer ->w2n log<=w2n stop ->w2n stop<=w2n tx ->
band_state head bs tx msg fence first region outer log stop s ->
band_state head bs tx msg fence first region outer log stop t.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Seed EndLog Stop (Rt & Old).
split.
{ destruct(get_code_regions s t bs pl rows n bo arr tx log builder msg fence first ret Prefix Cache Lo Hi After M Buf Run _ Rt)as(more & Final & Sub).
exact(runtime_subset t bs tx msg fence first _ more Final Sub). }
apply(band_frame_trans head s t bs outer log stop Old).
set(owns:=band_owns region bs stop)in *.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
intros x _;exact(f_equal(fun m=>m x)(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(owning_data_same s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(owning_storage_key_frame entry z bs tx msg fence first O
(owning_state_frame en entry _ _ _ _ _ _ eq_refl Pre) BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
assert(S0:outer_seed s bs outer)by exact(band_outer head s bs outer log stop Seed Old).
assert(Band:band_frame s u bs outer log stop).
{ intros a0 W;change(memory z a0=memory s a0);rewrite(Around a0).
- exact(f_equal(fun m=>m a0)(f_equal fst Before)).
- destruct S0 as(_ & _ & Bt & Tk);fold buf in Tk.
destruct W as[In|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
pose proof(code_mark_band u mid bs tx msg fence first buf O outer log stop Mu
(owning_state_frame z u _ _ _ _ _ _ eq_refl Ck) Cu Key Write BsR TxR MsgR
(or_introl(or_intror(conj eq_refl eq_refl))) (band_outer s u bs outer log stop S0 Band) Hi EndLog)as Bmid.
intros a0 W;rewrite(f_equal fst All:memory t=memory mid);exact(eq_trans(Bmid a0 W)(Band a0 W)).
Qed.
End Qz2bce.

Module Qz2bcf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz1d6c Qz218b Qz2186 Qz1d6e Qzd62 Qz3 Qz1 Qz1d74 Qz1d75 Qz436 Qz1a85 Qz22 Qzd57 Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz50 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz1d6c Qz218c Qz1d77 Qz3 Qz1 Qz436 Qz1a85 Qz46 Qzd57 Qzdfe Qz13a3 Qz60f Qzef9 Qz7e Qz9ff Qz5 Qz1d Qz9ec Qz5f Qz4b.

Import Qz2bc1 Qz2bce Qz2bbe Qz2bbd Qz2a1b Qz2bbb.
Theorem ext_code_band input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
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
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,state_frame y=state_frame x ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)
by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(account_band input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr
(proj1 Pre)(band_outer head en bs tab log buf Seed (proj2 Pre)) Gap LogBuf EndBuf)as(New & Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj New(band_frame_trans head en z bs tab log buf (proj2 Pre) Frame)).
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
pose proof(get_code_band en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf
RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf (Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.

Theorem size_read_band input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
startup_stack z ev rec /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After Seed LogBuf EndBuf Rows.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(ext_code_band input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys Site U P (N.le_trans _ _ _ Time Ck) Sponge Gap After Seed LogBuf EndBuf Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qz2bcf.

Module Qz2bd0.
Import Qz4b Qz46 Qz6b0 Qz15f0.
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
Import Qz18a Qz2a0 Qz1d6c Qz21e4 Qz222d Qz1d72 Qzd62 Qzdb Qz3 Qz1 Qzf0f Qzd91 Qze5 Qzd8a Qz17 Qz13a3 Qz2e4 Qz50 Qz843 Qz684 Qzd6c Qz5 Qz9fd Qz6b0 Qz152 Qzda Qzd66.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.



Import Qz2231 Qz21c3 Qz2bbd Qz2640 Qz2a1b Qz2bbb Qz9ec Qz2bbc Qzf0b Qz46 Qze1d Qzefd Qz67b Qz19a2 Qz1a70 Qzefa Qz1edc Qz162.
Lemma warm_event_older {F}(s t:state 64 F)hp item addr (base limit:word 64):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp item ->
88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n(table_address item) ->
warm_event s t (table_address item) addr ->
forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Hi R L Gap Cap Ord [E|(en & fin & ret & Start & End & T & K & V & SetCall)] a Lo Up.
- exact(f_equal(fun x:state 64 F=>memory x a) E).
- rewrite(f_equal (@memory 64 _)End:memory t=memory fin),<-(f_equal (@memory 64 _)Start:memory en=memory s).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Start;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Start;exact H).
assert(Re:reusable_instance_ready en hp item)by exact(proj1(truncate_row_frame s en hp item Start R)).
set(X:=fun b len=>b=base /\len=w2n limit-w2n base).
assert(A:apart_from X item).
{ intros b len c n [-> ->] Seg;pose proof(reusable_segment_above_address s hp item c n (proj1 R) Seg).
unfold segment_apart;lia. }
exact(reusable_set_segment en fin hp item addr (n2w 1) ret Re He Hi Me T K V SetCall base (w2n limit-w2n base) a
L ltac:(lia) ltac:(lia) (proj1(apart_as_segments X item)A _ _ (conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
Qed.
Lemma bal_warm_band {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b c ck head region tab buf:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n tx ->w2n buf<=w2n tx ->
message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Bal Addr C E (_ & _ & Bt & Tk) Gap LogEnd EndBuf (Ord & _) Base (Rt & Old).
destruct(bal_warm_regions s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Bal Addr C E _ Rt)as(more & R & Sub).
split;[exact(runtime_subset t bs tx msg fence first _ more R Sub)|].
destruct Bal as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_event_frame s t en z _ _ eq_refl Ft
(warm_after_event en z ev a (ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as Event.
pose proof Lay as(H & _ & Max & BL & TL & MF & Fst & Limit & _).
pose proof(proj2(proj2 LF))as((fl0 & Rows0) & Links0).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl0 a b (proj1(proj2 LF)) H Rows0(proj1 Links0)(proj2 Links0))as(_ & _ & _ & _ & Ra & _).
assert(Off:w2n tx<=w2n(table_address a))by(rewrite TA,(proj1 Links);lia).
pose proof(warm_event_older s t hp a _ bs tx M H Max Ra Base ltac:(lia) ltac:(lia) Off Event)as W.
intros x A;rewrite W;[exact(Old x A)| |].
all: destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2bd0.

Module Qz2bd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz1d71 Qz1d78 Qz2186 Qz1d6f Qz1d6e Qz218e Qz1d72 Qzd62 Qzdff Qz3 Qz1 Qz1cad Qze7e Qz437 Qz436 Qz1a85 Qz46 Qz93e Qz22 Qz11f8 Qzd57 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qzdfe Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz1a3 Qz5 Qz1d6a Qz1d Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.




Import Qz2bbd Qz2bc1 Qz2bd0 Qz2bc3 Qz2bbe Qz2bbb Qz2a1b Qz9ec Qz19a2 Qz67b Qz13e9 Qz50.
Theorem account_tail_band input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1d.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
message_warm_order h msg ->88<=w2n bs ->
let Rows:=band_state head bs tx msg fence first region tab log buf in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Seed Gap Bound Buf Warm Base Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Move:forall x y,state_frame y=state_frame x ->Rows x ->Rows y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
assert(Operand:forall x y,operand_heap x y ->Rows x ->Rows y).
{ intros x y (G & Dom & Byte & Words);exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) Buf Dom Byte ltac:(now rewrite G) Words). }
assert(Stack:forall stmt x y fuel out,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->startup_stack x ev rec ->evaluate(stmt,x)=(out,y) ->launch_flow out ->Rows x ->Rows y).
{ intros stmt x y fuel out Check Mx St RunX Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom & _ & Byte & _).
exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) Buf Dom Byte
(fun k I=>Keys k (in_or_app _ _ _ (or_intror I))) Words). }
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(Operand h t Done Init)|apply(Move l1 t F1)].
pose proof(Operand h u1 Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Move l2 l1 F2).
pose proof(Operand u1 u2 Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(Operand u2 l2 Done Rows2)|apply(Move l3 l2 F3)].
pose proof(Operand u2 u3 Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3 (proj1 LF3) E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3 (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1d.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Warm4:message_warm_order u4 msg).
{ pose proof(proj1 Init)as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Mf & Fh & _).
change(w2n hp<=scratchStart)in Hi.
refine(message_warm_order_frame h u4 msg ltac:(pose proof(w2n_lt hp);lia) _ Warm).
intros x Cell;unfold contained_word in Cell.
rewrite(proj2(proj2(stack_phrase_catalog_footprint chg u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3) E Logic.I)) x ltac:(lia)).
destruct Keep1 as(_ & _ & _ & W1);destruct Keep2 as(_ & _ & _ & W2);destruct Keep3 as(_ & _ & _ & W3).
rewrite W3,W2,W1 by lia;reflexivity. }
pose proof(bal_warm_band u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") head region tab buf M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed Gap ltac:(lia) Buf Warm4 Base Rows4)as Rows5.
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
apply(Move last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Move u5 en eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
destruct(account_band input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) (proj1(proj2(proj1(proj2(proj2 Ben))))) Sponge _
Kp Kb Kaddr (proj1 RowsE) (band_outer head en bs tab log buf Seed(proj2 RowsE)) Gap Bound Buf)as(New & Frame).
exact(conj New(band_frame_trans head en z bs tab log buf (proj2 RowsE) Frame)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(Stack T u6 last 3%nat r Ct (path_mapped _ _ _ _ Ms Next)
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(Move z u6 eq_refl (proj2 HZ))).
Qed.
End Qz2bd1.

Module Qz2bd2.
Import Qz2bcf.
Import Qz50.
Import Qz218d Qz1d76 Qz9ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz218f Qz1d78 Qz1ef3 Qz20bf Qz1d6e Qz3 Qz436 Qz1a85 Qz1bf Qz22 Qzd57 Qz1c9a Qzf1e Qz17 Qzdfe Qz13a3 Qz90 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1cd2 Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Import Qz2bd1 Qz2bbd Qz2bc3 Qz2a1b Qz19a2.
Theorem band_balance_dispatch input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call Seed LogBuf EndBuf Warm Base Old.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y [F|(_ & Dom & ByteEq & Keys & _)] Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(placed_rows_dispatch Q Keep main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[|split;[|exact(proj1 Ly)]].
2:{ pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Old)as Ih0.
assert(Wh:message_warm_order h msg)by(change(message_warm_order(state_frame h)msg);rewrite Eq;exact Warm).
destruct Kind as[->|[->| ->]].
- exact(account_tail_band input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate) Ih0).
- exact(account_tail_band input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate) Ih0).
- refine(account_tail_band input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base _ Ih0).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_band input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' head region tab buf
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Seed LogBuf EndBuf Rows).
}
destruct Kind as[->|[->| ->]].
- exact(account_tail_rows input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- exact(account_tail_rows input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- refine(account_tail_rows input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_rows input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End Qz2bd2.

Module Qz2bd3.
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

Import Qz2bc4 Qz2bcd Qz2bbd Qz2a1b Qz9ec Qz31c.
Import ListNotations.

Import Qz2bd2 Qz19a2.
Theorem band_balance_step input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(op=49 \/op=63 \/op=59) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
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
exact(band_balance_dispatch input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo items head region tab buf
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
Qed.

Theorem band_without_balance input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
message_warm_order x msg ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
88<=w2n bs ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Base Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|[E|[E|Bad]]];[apply Ne;left;auto|apply Ne;right;left;auto|apply Ne;right;right;auto|contradiction]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(band_balance_step input ctxt s0 k sys en u (w2n op) lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Kind Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After KeyGap
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(message_warm_order(state_frame en)msg);rewrite Eq;exact Warm.
Qed.
End Qz2bd3.

Module Qz2bd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d78 Qz1d81 Qz1d79 Qz1d80 Qz1d7f Qz1d6f Qz1d6e Qz218e Qz1d72 Qz11a8 Qzd62 Qzdff Qzdb Qz1 Qz437 Qz1a85 Qzfad Qz93e Qz113c Qz22 Qz11f8 Qzd57 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz684 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import Qzef9 Qz2bc3 Qz2bbd Qz2a1b Qz2bd0 Qz9ec Qz19a2 Qzdfe Qze5 Qz13e9 Qz67b Qzdff.
Lemma band_operand {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
operand_heap x y ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf (G & Dom & Byte & Words).
exact(band_low head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte ltac:(now rewrite G) Words).
Qed.
Lemma band_stack {F} stmt(x y:state 64 F) ev rec fuel out head bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->frame_record ev ->
startup_stack x ev rec ->evaluate(stmt,x)=(out,y) ->launch_flow out ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Check Mx Fr St RunX Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom & _ & Byte & _).
exact(band_low head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte
(fun k I=>Keys k (in_or_app _ _ _ (or_intror I))) Words).
Qed.
Theorem copy_charge_band input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order h msg ->88<=w2n bs ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
band_state head bs tx msg fence first region tab log buf h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\band_state head bs tx msg fence first region tab log buf t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\band_state head bs tx msg fence first region tab log buf u /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Before After Seed LogBuf EndBuf Warm0 Base Ord KeyGap Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(band_operand head h t bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf H Rows)|intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K)]. }
pose proof(band_operand head h u3 bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf H3 Rows)as Rows3.
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(band_state_frame head l3 t bs tx msg fence first region tab log buf F3 (band_stack copy_charge u3 l3 ev rec 2 _ head bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf Cc M3 Fr (proj1 LF3) E Lf Rows3)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(band_stack copy_charge u3 u4 ev rec 2 _ head bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1d.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
assert(Warm4:message_warm_order u4 msg).
{ pose proof(proj1 Rows)as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Mf & Fh & _).
change(w2n hp<=scratchStart)in Hi.
refine(message_warm_order_frame h u4 msg ltac:(pose proof(w2n_lt hp);lia) _ Warm0).
intros x Cell;unfold contained_word in Cell.
rewrite(proj2(proj2(stack_phrase_catalog_footprint copy_charge u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3) E Logic.I)) x ltac:(lia)).
exact(proj2(proj2(proj2 H3)) x ltac:(lia)). }
pose proof(bal_warm_band u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") head region tab buf
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 Seed KeyGap ltac:(lia) EndBuf Warm4 Base Rows4)as Rows5.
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
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.
End Qz2bd4.

Module Qz2bd5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz1d6e Qz2f5 Qzf95 Qzf97 Qz1a85 Qz113c Qz1bb9 Qzd57 Qz17 Qz13a3 Qz1c0b Qz7e Qz1950 Qz5 Qze5f Qz1d Qz162 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz2bbd Qz2bc3 Qz2bd4 Qz2a1b Qzdfe Qz13e8.
Example expand_catalog_frame:List.Forall expand_keeps_global catalog_opcode_keys.
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma copy_expand_band {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head region tab buf:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
outer_seed head bs tab ->storage_key_order bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).

intros Seed Ord EndBuf Rows.
refine(band_low head x t bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf Dom Be _ Low Rows).
intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed & Ok).
exact(run_keeps_key key expand_member Closed (expand_body,u) (proj1 M) Ok _ t Body).
Qed.
End Qz2bd5.

Module Qz2bd6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz1d81 Qz21a8 Qz1d82 Qz21a9 Qz20c0 Qz218c Qz1d77 Qz1d80 Qz1d7f Qz1d6e Qzd62 Qz3 Qz1 Qze7e Qzf95 Qz436 Qz1a85 Qzfad Qz46 Qz113c Qz22 Qz1bb9 Qzd57 Qz45b Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz684 Qz1a3 Qz5 Qz1d30 Qz1d Qz1197 Qz9ec Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz2bbd Qz2bc3 Qz2bd4 Qz2a1b Qzdfe Qz13e8.
Import Qz2bcf Qz2bd5 Qz19a2.
Theorem copy_lookup_band input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1d.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order h msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf h ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\band_state head bs tx msg fence first region tab log buf t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\band_state head bs tx msg fence first region tab log buf u /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Seed LogBuf EndBuf W0 Floor Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_band input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Root Buf Bh U P Before After Seed LogBuf EndBuf W0 Floor Order KeyGap Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz1d.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_band start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head region tab buf
C Hit M Bx Bf Ba Ent Eval Seed Order EndBuf RowsX)as RowsY.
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
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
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
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_band input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge KeyGap After Seed LogBuf EndBuf
(band_state_frame head y en bs tx msg fence first region tab log buf Frame RowsY) RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:len_aligned h ev ->metered_stack h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached Qz1d.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(band_state_frame head z u bs tx msg fence first region tab log buf eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End Qz2bd6.

Module Qz2bd7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d78 Qz1d81 Qz1d84 Qz1d6f Qz1d6e Qz1918 Qz1c0d Qzdff Qz3 Qz1c12 Qz1d83 Qz1a85 Qz113c Qzd57 Qz45b Qz45f Qz11f6 Qz17 Qz13a3 Qzed6 Qz2ff Qzef9 Qz31f Qz7e Qz461 Qz51 Qz843 Qz5 Qz1d6a Qz1197 Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz2bbd Qz2bc3 Qz2bd4 Qz2a1b Qzdfe Qz13e8.
Import Qz21ab.
Lemma copy_buffer_band {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r head region tab buf:
outer_seed head bs tab ->storage_key_order bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(band_operand head x z bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf (conj G(conj D(conj B Low))) Rows). }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma copy_tail_band {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head region tab buf:
outer_seed head bs tab ->storage_key_order bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\band_state head bs tx msg fence first region tab log buf u).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(band_operand head s t bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_band u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o head region tab buf Seed Ord EndBuf K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(band_stack copy_pc y z ev rec 3 r head bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf CheckPC My Fr St R Lf K).
Qed.
End Qz2bd7.

Module Qz2bd8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d6c Qz21aa Qz20c5 Qz20c6 Qz1d84 Qz21ab Qz1ef3 Qz1d6e Qz3 Qz1cad Qz436 Qz1a85 Qz1bf Qzd8a Qz113c Qz22 Qz11f8 Qzd57 Qz45b Qz1c9a Qzf1e Qzf23 Qz17 Qzdfe Qz13a3 Qz90 Qz11d3 Qz2ff Qz60f Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz1197 Qz9ec.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Import Qz2bbd Qz2bc3 Qz2bd4 Qz2a1b Qzdfe Qz13e8.
Import Qz2bd6 Qz2bd7 Qz19a2 Qz21ac Qz1ef3.
Theorem extcopy_body_band input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order h msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf h ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\band_state head bs tx msg fence first region tab log buf y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(copy_lookup_band input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(copy_tail_band u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head region tab buf Seed Order EndBuf Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(band_state_frame head last y bs tx msg fence first region tab log buf Frame Cl)).
Qed.

Theorem extcopy_dispatch_band input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Cells Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y [F|(_ & Dom & ByteEq & Keys & _)] Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(placed_rows_dispatch Q Keep main sys s t ev rec 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 8) At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Rows)as Ch0.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }

assert(Wh:message_warm_order h msg)by(change(message_warm_order(state_frame h)msg);rewrite Eq;exact W0).
destruct(extcopy_body_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Before KeyGap After (rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Cells) Run Good)as(Stack & Ry);refine(conj Ry(conj _ Stack)).
destruct(extcopy_body_band input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Before KeyGap After Seed LogBuf EndBuf Wh FloorBs Ch0 Run Good)as(_ & By);exact By.
Qed.
End Qz2bd8.

Module Qz2bd9.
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

Import Qz2bc4 Qz2bcd Qz2bbd Qz2a1b Qz9ec Qz31c.
Import ListNotations.

Import Qz2bd8 Qz19a2.
Theorem band_copy_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Ready Root Site U P Time Floor Before After KeyGap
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
intros Seed LogBuf EndBuf W0 FloorBs.
exact(extcopy_dispatch_band input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo items head region tab buf
D Ready Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows).
Qed.

Theorem band_without_copy input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
message_warm_order x msg ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->88<=w2n bs ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Fuel Base Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=60))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(band_copy_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After KeyGap
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(message_warm_order(state_frame en)msg);rewrite Eq;exact Warm.
Qed.
End Qz2bd9.

Module Qz2bda.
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
Import Qz1a55 Qz1a59 Qz1aa1 Qz1a93 Qzd62 Qz319 Qz3 Qz2f5 Qz437 Qz1a9f Qz1a88 Qz177c Qz436 Qz1a85 Qz22 Qzd57 Qz43d Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qzc77 Qz1a3 Qz5 Qz67b Qz1d Qz13d8 Qz1aa0 Qz1454 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2bbd Qz2bbe Qz2a1b Qz2488 Qz6b5 Qz6b3 Qzd66 Qz46 Qz9ec Qz6b0 Qz889 Qzdb Qz9fd Qz2bbf.
Theorem storage_witness_band input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Init Gap EndBuf (Own & Old).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.

split;[exact(storage_witness_reservations input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time _ Own)|].
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=journal_bytes)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h & os & fs & ws & Lay).

destruct(band_outer head s bs outer log buf Init Old)as(Slot & _ & Bt & Tk).
intros a Wd;rewrite <-(Old a Wd).
destruct Wd as[Inside|[-> | -> ]].
- apply(W log (w2n fence-w2n log) a);[right;left;auto|unfold contained_word;lia|lia|lia|lia|lia].
- apply(W bs 80 (bs+n2w 32)%w);[left;left;auto| |lia|lia|lia|];
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & Eold).
destruct(row_binding_member s bs block_rows pre (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq & ((_ & Q) & _)).
change(gas_cell s bs 32=Word(table_address q))in Q.
assert(Addr:table_address q=outer)by congruence.
apply(W outer 88 (outer+n2w 56)%w).
+ left;right;right;right;right;exists q;split.
* exists h,os,fs,ws;split;[exact Lay|split;[exact Ext|]].
apply in_or_app;right;apply in_or_app;left;apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq;apply in_elt.
* left;auto.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ lia.
+ lia.
+ lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2bda.

Module Qz2bdb.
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
Import Qz993 Qzd6b Qzdf9 Qz1ef5 Qz1ef6 Qz1a55 Qz1ef7 Qz1a59 Qz1a6b Qz1f21 Qz1ef9 Qzd62 Qzdb Qz3 Qz1 Qz994 Qz1a85 Qzd57 Qz17 Qzdfe Qz1aa8 Qz50 Qz18bb Qz5 Qz9fd Qz9ec Qz179f Qz6b0 Qz162 Qzd66 Qz889 Qze1d.
Import Qz248f Qz2495.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2bbf Qz2bbe Qz2bbc Qz2a1b Qz2bbb Qz2221 Qz2640 Qz2bbd Qz1822 Qz67b Qz46.
Import Qz2486.
Theorem storage_block_band {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Ready Before Rows K Run Init Gap EndBuf (Rx & Old).
set(X:=band_owns region bs buf)in *.
split.
{ exact(readable_storage_block_reservations head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result M After Ready Before Rows K Run X Rx). }
assert(Seed:outer_seed s bs outer)by exact(band_outer head s bs outer log buf Init Old).
intros x A0;rewrite <-(Old x A0).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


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
assert(Band:O(block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)))by(right;right;split;reflexivity).
assert(Se:outer_seed en bs outer)by(change(outer_seed(state_frame en)bs outer);rewrite Entry;exact Seed).
destruct(mark_outer_frame en fin bs tx msg fence first tab key (n2w 1) ret outer O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (linked_mark_support en O tab key TargetE) T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
rewrite(f_equal (@memory 64 _)Exit:memory t=memory fin),<-(f_equal (@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia.
- apply(Keep _ _ _ BsR);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.

Theorem storage_mark_band {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Order Before Rows K Run Init Gap EndBuf (Rx & Old).
set(X:=band_owns region bs buf)in *.
split.
{ exact(storage_mark_reservations head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L M After Order Before Rows K Run X Rx). }
assert(Seed:outer_seed s bs outer)by exact(band_outer head s bs outer log buf Init Old).
intros x A0;rewrite <-(Old x A0).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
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
assert(Band:O(block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)))by(right;right;split;reflexivity).
assert(Se:outer_seed en bs outer)by(change(outer_seed(state_frame en)bs outer);rewrite Entry;exact Seed).
destruct(mark_outer_frame en fin bs tx msg fence first tab key (n2w 1) ret outer O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark Q T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
rewrite(f_equal (@memory 64 _)Exit:memory t=memory fin),<-(f_equal (@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia.
- apply(Keep _ _ _ BsR);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
End Qz2bdb.

Module Qz2bdc.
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
Import Qz2485 Qz1f1b Qz1ef2 Qz1cc4 Qz1efd Qz1efc Qz1a55 Qz1a59 Qz1a6b Qz1d6e Qz1f1a Qz1f22 Qz1f0f Qz1f21 Qz2486 Qz1cc2 Qz1cc0 Qzd62 Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz436 Qz1a85 Qz1688 Qzd57 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz50 Qz5 Qz100d Qz9ec Qz6b7 Qz170f Qz8c.
Import Qz248f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2bdb Qz2bbd Qz2bbe Qz2bbc Qz2a1b Qz2bbb Qz46.
Theorem storage_prefix_band {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n sponge_frontier<=w2n pl ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
outer_seed head bs outer ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf c ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
band_state head bs tx msg fence first region outer log buf mid /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound (Own & Old).
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
assert(I:band_state head bs tx msg fence first region outer log buf x1).
{ split;[exact(Pre _ Own)|].
intros a W;change(memory z1 a=memory head a).
rewrite(U1 a);[exact(Old a W)|].
destruct Init as(_ & _ & Bt & Tk).
destruct W as[In|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
refine(storage_mark_band head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items outer region
Mx After Order Gx _ (bind_same _ _ _) Mark Init Gap Bound I).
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
End Qz2bdc.

Module Qz2bdd.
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
Import Qz1ef2 Qz1cc4 Qz1a55 Qz1a59 Qz1a6b Qz1d6e Qz1f20 Qz1f1f Qz1f22 Qz2486 Qz2487 Qz1cc2 Qz1f2c Qz2488 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830.
Import Qz248f Qz2495 Qz2490.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2bda Qz2bdc Qz2bdb Qz2bbd Qz2a1b.
Theorem get_storage_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_prefix_band head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region
Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound Live)as(mid & last & L & End & Close & Prefix & A & Km & Cm & Gm & Rm).
refine(band_state_frame head last t bs tx msg fence first region outer log buf Close _).
pose proof(lreach_reached _ _ _ _ L)as Reached.
destruct(storage_read_split read_storage_body c mid last addr v Reached (proj1(path_mapped _ _ _ _ M Reached)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(band_state_frame head mid last bs tx msg fence first region outer log buf Frame Prefix).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(storage_block_band head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write Init Gap Bound
(band_state_frame head mid mark bs tx msg fence first region outer log buf Entry Prefix))as Updated.
refine(band_state_frame head done_ last bs tx msg fence first region outer log buf Exit _).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(storage_witness_band input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (NOrder nib Nib) _ Read Timed Init Gap EndBuf (band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+ destruct Order;lia.
+ apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End Qz2bdd.

Module Qz2bde.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz1ef2 Qz1cc4 Qz1a55 Qz1a59 Qz1a6b Qz1f1d Qz1f1e Qz1d6e Qz1f1f Qz2489 Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz2292 Qz1f32 Qz1.
Import Qz248f Qz2494 Qz2496.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2bbd Qz2bc3 Qz2bdd Qz2a1b Qz46.
Theorem sload_get_band input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf t /\G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(T:has_word x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(sload_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.

exact(get_storage_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Init LBuf EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
exact(readable_beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End Qz2bde.

Module Qz2bdf.
Import Qz16ea.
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
Import Qzd6b Qz2485 Qz1efd Qz1efc Qz1a55 Qz1a59 Qz1a6b Qz1d6e Qz1f0f Qz1f16 Qzd62 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qzf16 Qz17e Qz16f6 Qz1710 Qz16f8 Qz1a85 Qze5 Qzd57 Qzf1d Qz17 Qzdfe Qzded Qz63 Qz3c Qz50 Qz843 Qz18bb Qzd6c Qz5 Qz9fd Qz9ec Qz6b7 Qz170f Qz6b0 Qzf80 Qz9f7 Qz8c.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* On a storage access the selected table is the second warm row.
   The 52-byte temporary key lies below the journal and the message. *)
Import Qz2bd0 Qz2bbd Qz248b Qz2231 Qz2a1b Qz46.
Lemma storage_warm_band {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run Init Bound EndBuf (Own & Old).
split;[exact(storage_warm_reservations head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run _ Own)|].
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
change(gas_cell e msg 160=Word(table_address b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }

assert(Event:warm_event e u2 (table_address b)(block_key_address bs)).
{ right;exists e,u2,v2;exact(conj eq_refl(conj eq_refl(conj T(conj K(conj V Run2))))). }
assert(High:w2n tx<=w2n(table_address b)).
{ destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B;lia. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & MF & FH & _).
pose proof(warm_event_older e u2 hp b _ bs tx Me Hp Lim Tb2 ltac:(lia) ltac:(lia) ltac:(lia) High Event)as W.
destruct Init as(_ & _ & Bt & Tk).
intros x A0;rewrite(f_equal (@memory 64 _) Final:memory (leave_local c u1(strlit "k"))=memory u2).
rewrite W;[change(memory z1 x=memory head x);rewrite(U1 x);[exact(Old x A0)|]| |].
all: destruct A0 as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2bdf.

Module Qz2be0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2485 Qz1d6f Qz1a55 Qz1a59 Qz1d93 Qz1a6b Qz1f12 Qz1d94 Qz1d6e Qz1d95 Qz248b Qzd62 Qz3 Qz2a5 Qzf16 Qz1710 Qz16f5 Qz1a85 Qz46 Qze5 Qz1688 Qzd57 Qzf1e Qz17 Qzdfe Qza4 Qz2ff Qz1a6 Qz31f Qz7e Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz2bdf Qz2bbd Qz2a1b Qz46.
Theorem sload_prelude_band {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
Qz7e.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
G x ->R x ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf y.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx Init Bound EndBuf Live.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).

exact(storage_warm_band head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v outer region ltac:(lia) Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Run Init Bound EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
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
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(pose proof(w2n_lt log);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).

destruct Live as(Own & Old).
split.
- refine(buffer_reservations x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ _ Own).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
- pose proof RM as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
destruct Init as(_ & _ & Bt & Tk).
intros u A;rewrite <-(Old u A).
destruct W as[Heap|[Key|Block]];[apply Heap|apply Key|apply Block].
all: destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2be0.

Module Qz2be1.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import panLang.
Import Qzedd Qzed7 Qz464 Qz2485 Qz1cc4 Qz1efd Qz1d80 Qz1d7c Qz1d6f Qz1f11 Qz1a55 Qz1a59 Qz1f12 Qz1f15 Qz1f33 Qz248a Qz1d99 Qz1f1d Qz248c Qz1d6e Qz1f1f Qz1d95 Qz1f34 Qz109f Qzd62 Qzdb Qz3 Qz2a5 Qz436 Qz1a85 Qze5 Qzd57 Qz45b Qzf1e Qz17 Qz946 Qzdfe Qz1bdc Qz944 Qz1aa8 Qz1aab Qz2ff Qz60f Qz945 Qz7e Qz12f9 Qz51 Qz1950 Qz1a3 Qz1a51 Qz5 Qz100d Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz2292 Qz1403.
Import Qz248f Qz2494.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz2bbd Qz2bc3 Qz2bdd Qz2a1b Qz46.
Import Qz2bde Qz2be0.
Theorem sload_band_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf h ->band_state head bs tx msg fence first region outer log buf t /\R t /\bank_words h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Init LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>band_state head bs tx msg fence first region outer log buf y).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Hx & Gx & Rx).
split.
{ refine(band_low head x y bs tx msg fence first region outer log buf Init (proj2 Order) EndBuf Dom Byte _ _ Hx).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj IH (conj Gh Rh)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (LiveX & Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
split.
{ refine(band_low head x z bs tx msg fence first region outer log buf Init (proj2 Order) EndBuf Dom Byte _ LowW LiveX).
intros name In;apply Keys;apply in_or_app;now right. }
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(readable_sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Own & Old);split.
+ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ _ Own).
intros u _ I _;exact(Words u I).
+ destruct Init as(_ & _ & Bt & Tk).
intros u A;rewrite <-(Old u A);apply Words.
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(sload_get_band input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v outer region D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia) Init LBuf EndBuf LiveX)as(Keep & Rest).
exact(conj Keep Rest).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
exact(sload_prelude_band head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx Init LBuf EndBuf LiveX).
Qed.
End Qz2be1.

Module Qz2be2.
Import Qz1aa2 Qz1f39 Qzea5.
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

Import extra.
Import Qz1eed Qz1ef2 Qz1cc4 Qz1d7c Qz1a55 Qz1a48 Qz1a59 Qz1a6b Qz1ef3 Qz1eea Qz248d Qz1f35 Qz1f1d Qz1d6e Qz1f1f Qz1ee9 Qz1da0 Qz1da1 Qz1d9f Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qzd57 Qz160d Qzf1e Qz17 Qz1aa8 Qz1aab Qz1aaa Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qze5f Qz1d Qz9ec Qz6b7 Qz162 Qz1830.
Import Qz2292.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2bbd Qz2bc3 Qz2bdd Qz2a1b Qz46.
Import Qz2be1 Qz248f.
Theorem sload_dispatch_band input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->(installed_key_before start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->readable_block s bs target ->
witness_cache_after_workspaces start ws ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->cache_locations pl bs msg cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run OuterInit LBuf EndBuf IH.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=band_state head bs tx msg fence first region outer log buf).
assert(KeepBand:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y [F|(_ & Dom & ByteEq & Keys & _)] Words Start.
- exact(band_state_frame head x y bs tx msg fence first region outer log buf F Start).
- exact(band_low head x y bs tx msg fence first region outer log buf OuterInit (proj2 Order) EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(placed_rows_dispatch Q KeepBand main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run))).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sload)h)in Body.
change(evaluate(function_body guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After O BA LowFloor (fun q u L=>Sk q u(lreach_reached _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _ (lreach_reached _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(cache_prefix_reads _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq x (set_locals ls(dec_clock x)) ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
destruct(sload_band_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r outer region D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End OuterInit LBuf EndBuf (band_state_frame head s h bs tx msg fence first region outer log buf Eq IH))
as(Reserve & Ry & Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
exact Reserve.
Qed.
End Qz2be2.

Module Qz2be3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cb5 BBCopy Qz2292 Qz1d7c Qz2063 Qz2397 Qz230d Qz2395 Qz2312 Qz2484 Qz22f5 Qz20cd Qz22bd Qz248e Qz22be Qz22c2 Qz1f41 Qz2218 Qz1f42 Qzd62 Qz3 Qz437 Qz160b Qz436 Qzd91 Qz1bf Qz46 Qzd8a Qz22 Qzd57 Qz1ad0 Qz17 Qz19a2 Qz90 Qz60f Qz7e Qz5 Qz1d Qz9ec Qz1175 Qz1830.
Import Qz2316 Qz2430 Qz248f Qz2493 Qz2497.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Import BBCopy Qz2390 Qz21c2 Qz2199 Qz1cba Qz21e4 Qz20c8 Qz21c5 Qz2565 Qz2589 Qz1a44 Qz21b4 Qz21b1 Qz24dc Qz21b3 Qz2316 Qz2097 Qz1d7c Qz2064 Qz2063 Qz223c Qz21a7 Qz24c9 Qz24cf Qz2430 Qz253d Qz24e2 Qz2456 Qz24f0 Qz24e4 Qz24ed Qz2395 Qz24e8 Qz247e Qz2312 Qz24e6 Qz247c Qz22ed Qz2482 Qz1f41 Qz21ae Qz25c0 Qz25c2 Qz1f55 Qzd62 Qzdb Qz3 Qz437 Qz160b Qz2da Qz13d2 Qz1403 Qz1b19 Qz436 Qzd91 Qz1bf Qz46 Qz1c5 Qz1c2 Qzd8a Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz1bed Qz1c9a Qz17 Qz90 Qz1b00 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1175.
Import Qz1a6b Qz2be2 Qz2bbd Qz2a1b Qz2bcd Qz1a55 Qz31c.
Theorem sload_body_band input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n(block_key_address bs)+64<=w2n log ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low After Key Kpl PL Layout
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
destruct Layout as(ws & cache & items & Work & _ & _ & Loc & Prefix & Sep & Rows).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))
as(cm & target & Ptr & Cell & Slot & Account).
exact(sload_dispatch_band input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak ws kb cache items cm target tab region D M Base Root Site Time U P Sponge Nib HeadPath (or_intror Kpl) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl Slot) Ptr Cell Account Work Prefix Sep Loc Rows G Fetch Call).
Qed.
Import ListNotations.
Theorem band_without_sload input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=84))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(sload_body_band input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Nib HeadPath KeyGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G) O BA Low After Key Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed LogBuf EndBuf Ia).
Qed.
End Qz2be3.

Module Qz2be4.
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
Import Qzdb Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz2da Qz352 Qz1bf Qz46 Qz2b2 Qze5 Qzd8a Qz45b Qz17 Qz90 Qz10 Qzef9 Qz7e Qz50 Qz1919 Qz5 Qz1cd2 Qz1cd3 Qzc Qzed0.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.


Import Qz13e8 Qz2bbd Qz2a1b Qz2bc3 Qz9ec.
Lemma simple2_band_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec head bs tx msg fence first region tab log buf:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n rec ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
let I:=band_state head bs tx msg fence first region tab log buf in
let Q:=fun y:state 64 F=>I y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
I y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->I out.
Proof.
intros Live Site Fetch M Fe Gap Low Seed Order EndBuf I Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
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
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(band_state_frame head z (set_locals (locals a) z) bs tx msg fence first region tab log buf eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.

destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(band_state_frame head u out bs tx msg fence first region tab log buf End _).
exact(band_low head entry u bs tx msg fence first region tab log buf Seed Order EndBuf Dom Byte Keys (fun addr H0=>Words addr ltac:(lia)) (band_state_frame head z entry bs tx msg fence first region tab log buf eq_refl Qz)).
Qed.
End Qz2be4.

Module Qz2be5.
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
Import Qz1ef2 Qz1cc4 Qz20dd Qz29a7 Qz1a55 Qz248f Qz2495 Qz2490 Qz1a6b Qz1d6e Qz1f1f Qz2b45 Qz2488 Qz2b47 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz9fd Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(function_body guestFn_get_storage_original).
Import Qz2bda Qz2bdc Qz2bdb Qz2bbd Qz2a1b.
Theorem original_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(band_state_frame head c t bs tx msg fence first region outer log buf Frame Live).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(storage_block_band head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write Init Gap Bound
(band_state_frame head c mark bs tx msg fence first region outer log buf Entry Live))as Updated.
refine(band_state_frame head done_ t bs tx msg fence first region outer log buf Exit _).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(storage_witness_band input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (NOrder nib Nib) _ Read Timed Init Gap EndBuf (band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+ destruct Order;lia.
+ apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End Qz2be5.

Module Qz2be6.
Import Qz1aa2.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz1ef2 Qz1cc4 Qz2b48 Qz1f40 Qz2292 Qz2b55 Qz20fd Qz29a7 Qz1a55 Qz248f Qz2499 Qz249a Qz2496 Qz1a6b Qz1f39 Qz2132 Qz2133 Qz213a Qz215e Qz1d6e Qz1f1f Qz109f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz1a3 Qzf0b Qz5 Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2bbd Qz2bc3 Qz2bdd Qz2a1b Qz46.
Import Qz2be5.
Theorem store_original_band input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
Qz7e.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->(G t /\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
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
- exact(original_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Init LBuf EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
Qed.
Theorem store_current_band input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
readable_block x bs target ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->
(G t /\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(readable_sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(readable_beacon_get_storage_original input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr (All _ _ Visit) Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep OriginHead InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(readable_original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(readable_block_frame x z bs target (eq_sym Close) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
split.
{ exact(readable_beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ OriginHead (cache_input_gap pl bs msg next ltac:(lia) ltac:(lia) LocZ)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
{
exact(get_storage_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb outer region D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time Init LBuf EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
Qed.
End Qz2be6.

Module Qz2be7.
Import Qz1aa2.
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
Import list.
Import pan_commonProps.
Import Qz1cc4 Qz1efd Qz22b1 Qz1f40 Qz2292 Qz255b Qz1efc Qz29a7 Qz1a55 Qz2702 Qz27fa Qz2704 Qz248f Qz24a1 Qz249a Qz1a59 Qz1a6b Qz24a3 Qz24a6 Qz1f15 Qz1f39 Qz2132 Qz2135 Qz214a Qz2136 Qz1d6e Qz1f1f Qz2b43 Qz2804 Qz2b56 Qz2810 Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qz1ebf Qzd57 Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz1a3 Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Import Qz2bdf Qz2be6 Qz2bbd Qz2a1b Qz2bbb Qz46.
Theorem store_body_band sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->

runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf h ->
G h ->R h items ->
let Live:=fun u=>G u /\pinned_reads origin u bs tx msg /\band_frame head u bs tab log buf /\pending_reservations h u bs pl rows n bo arr tx log builder msg fence first in
pinned_reads origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Live x ->Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init LBuf EndBuf (Start & Old) Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0 & _ & _ & _ & _ & _ & Hi0 & _ & TF0 & FM0 & MF0 & FH0 & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Range:forall ptr,protected_band bs tab log buf ptr ->
w2n bs<=w2n ptr /\w2n ptr+8<=w2n tx /\
(w2n ptr+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n ptr)).
{ intros ptr A0;destruct Init as(_ & _ & Bt & Tk).
destruct A0 as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt top0);lia);lia. }
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t).
2:{ destruct Done as(Gt & _ & Bt & Pt);exact(conj(Pt (RM t Gt) _ Start) Bt). }
refine(sstore_flow h t ev Live r lower M Ev Fr _ _ (conj Gh(conj Ih(conj Old(fun _ _ RX=>RX)))) Run Good Time).
- intros x y Mx Op (Gx & Ix & Mem & Pre).
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:band_frame head y bs tab log buf).
{ intros loc A0;destruct(Range loc A0)as(Lx & Hx & Side).
rewrite(proj2(proj2(proj2 Op)) loc ltac:(lia));exact(Mem loc A0). }
refine(conj Gy(conj _ (conj My (pending_operand h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Op Pre)))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM y Gy)
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp (RM x Gx)(RM y Gy) H Dm B _)) Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here (Gx & Ix & Mem & Pre) En Body Bound.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx (conj Gl(conj Dom(conj Byte _))) Gx).
intros ptr H;change scratchStart with (w2n heap_limit)in H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- exact(evm_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia) Before ltac:(lia) O BA Low Gl Dom Byte W).
- exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL (proj1 Order) Gap ltac:(lia) O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM z Gz) _ Dom Ix).
pose proof(RM x Gx)as(top & _ & _ & _ & H & _ & Cap & _).
destruct Eff as[S|[W|W]].
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros;apply W;right;lia.
- exact(read_peers_key x z bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl Dom Byte W (RM x Gx)). }
split.
{ intros loc A0;destruct(Range loc A0)as(Lx & Hx & Side);rewrite <-(Mem loc A0);destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;lia. }
refine(pending_buffer h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(saved_warm_entry head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_ & Rx).
destruct(proj2(readable_sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(runtime_warm_reads origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML Order (RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix) Body). }
pose proof(storage_warm_packet sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low Ge
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)as Wp.
pose proof(storage_warm_band head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v tab region ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low Ge
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body Init LBuf EndBuf (band_state_frame head x e bs tx msg fence first region tab log buf eq_refl (conj (Pre (RM x Gx) _ Start) Mem)))as BandWarm.
assert(Next:packet_reservations x z bs tx msg fence first sel)
by exact(packet_reservations_trans x e z bs tx msg fence first sel (packet_reservations_frame x e bs tx msg fence first sel eq_refl) Wp).
split.
{ exact(proj2 BandWarm). }
intros _ X RX;exact(proj1(Next X (Pre (RM x Gx) X RX))).
+ destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(store_original_band input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound Init LBuf EndBuf (conj (Pre (RM x Gx) _ Start) Mem))as(_ & NextBand).
destruct(store_original_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj (Keep Ix) (conj _ _))).
* exact(proj2 NextBand).
* intros _;exact(preserve_reservations_trans h x z bs tx msg fence first (Pre Rx) Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:readable_block x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(created_key_reads x bs tx msg fence first target (created_key_keep h x bs tx msg fence first target (Pre (RM x Gx)) Created) Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target (RM x Gx) Index Pos). }
destruct(store_current_packet sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_ & Next).
destruct(store_current_band input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Init LBuf EndBuf (conj (Pre (RM x Gx) _ Start) Mem))as(_ & NextBand).
destruct(store_current_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz (conj _ _))).
* exact(proj2 NextBand).
* intros _ X RX;exact(proj1(Next X (Pre (RM x Gx) X RX))).
+ exact(Write site args x p ls rt v z At Here (conj Gx(conj Ix(conj Mem Pre))) En Body Bound).
Qed.
End Qz2be7.

Module Qz2be8.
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
Import Qzd6b Qz29a7 Qz1a59 Qz233a Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz7e Qz18bb Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz2bc2 Qz2bc1 Qz2bbc Qz2bbe Qz2bbd Qz2a1b Qz2bbb Qz9ec Qz1822 Qz46.
Theorem optional_band input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first head region outer buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,((account_key_phase true s tx key /\account_block_key s bs key) \/
(table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key)) ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM Init Gap L B0 (RX & Old).
set(X:=band_owns region bs buf)in *.
pose proof(band_outer head s bs outer log buf Init Old)as Seed.
assert(G:w2n(block_key_address bs)+64<=w2n tx)by lia.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(W0: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\outer_seed u bs outer)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
exact(seed_words en last bs outer tx msg fence first hp O Ro H G Keep Fz). }
assert(Result:runtime_tables_owning t bs tx msg fence first O /\outer_seed t bs outer /\frozen O bs s t).
{ destruct Kind as[(Kp & Kb)|(Kp & Kb)].
- destruct(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)as(_ & Own & Keep).
exact(conj Own(conj (proj2(proj2(seed_optional_account _ s s t outer key ret bs pl rows n bo arr tx log builder msg fence first O Ms (reached_root _ _) RM Tables Seed BsR TxR MsgR Kp Kb Ka W0 Run))) Keep)).
- refine(proj2(resident_outer outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR s
_ s s t key ret Ms (reached_root _ _) RM Kp Kb Ka Run _ (conj Tables(conj Seed(fun a _=>eq_refl))))).
intros x y v Hit R Read (T & A & Y).
destruct(W0 x y v Hit (conj R(conj T A)) Read)as(Ry & Ty & Ay).
exact(conj Ry(conj Ty(conj Ay(proj2(proj2(W x y v Hit (conj R(conj T Y)) Read)))))). }
destruct Result as(Own & (_ & Final & _) & Fz).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
refine(band_frame_trans head s t bs outer log buf Old _).
pose proof Seed as(Name & Root & Bt & Tk).
intros a [Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(block_key_address bs),(receipt_region_size (block_key_address bs)(band_end buf)).
split;[right;right;auto|unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia].
- apply Fz;split;[rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End Qz2be8.

Module Qz2be9.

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
Import list.
Import pan_commonProps.
Import Qz22b1 Qz249f Qz212e Qz1efc Qz2b51 Qz29a7 Qz1a55 Qz1a59 Qz1a6b Qz2122 Qz1d6e Qz2110 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz115a Qz50 Qz1a3 Qz5 Qz1d Qz1605 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Import Qz2bbd Qz2be8 Qz2a1b Qz9ec.
Theorem sstore_band_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\band_state head bs tx msg fence first region tab log buf en /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head region tab buf
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (or_introl(conj (account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block))) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables)) Init Gap LBuf EndBuf (band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_band_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\band_state head bs tx msg fence first region tab log buf en /\preserves_reservations s en bs tx msg fence first /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
pose proof(preserve_reservations_frame s account bs tx msg fence first Entry)as Pre.
destruct(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target Pre Created)
(read_indexes_state_frame s account bs tx Entry Ix))as(Phase & Block).
destruct(resident_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head region tab buf
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (or_intror(conj Phase Block)) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables)) Init Gap LBuf EndBuf (band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Saved:packet_reservations s after bs tx msg fence first (fun _ _=>False)).
{ apply(packet_reservations_trans s account after bs tx msg fence first (fun _ _=>False) (packet_reservations_frame s account bs tx msg fence first (fun _ _=>False) Entry)).
exact(resident_packet (fun _ _=>False) input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
split;[exact(preserve_reservations_trans s after x bs tx msg fence first (fun X R0=>proj1(Saved X R0)) (preserve_reservations_frame after x bs tx msg fence first E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qz2be9.

Module Qz2bea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qz2119 Qz254e Qz249c Qz2127 Qz2126 Qz2122 Qz1 Qz1718 Qz1721 Qz1a85 Qzd57 Qz1611 Qz17 Qzefa Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1605 Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import Qz1a51 Qz1edc Qz2a1b Qz2bbb Qz9ec Qz46.
Import ListNotations.

(* Both possible write targets are above the transaction record. Use
   just that target in the table group, reserving the journal and the
   two older intervals on either side of it. *)
Theorem selected_band {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count target ret tab buf:
mapped s ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
outer_seed s bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=lo ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
band_frame s t bs tab log buf.
Proof.
intros M (Count & _ & Id & Live & Targets & Ptr & Keys & Inner & Floor & Cover & Choice)
(_ & _ & Bt & Tk) Low Gap After EndBuf Lower Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
assert(OH:w2n(table_address outer)<=w2n hp).
{ pose proof(ready_segments_below s hp outer (table_address outer) 88 (proj1 Ro) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+journal_bytes):word 64)).
assert(Post:w2n post=w2n log+journal_bytes)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun (b:word 64) len=>(b=log /\len=journal_bytes) \/(b=bs /\len=w2n log-w2n bs) \/ (b=post /\len=w2n buf-w2n post)).
assert(Size:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,reusable_instance_ready s hp r ->w2n tx<=w2n(table_address r) ->reusable_instance_group s hp X [r]).
{ intros r R Above;split.
- intros q [<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(reusable_segment_above_address s hp r c n R Seg).
unfold segment_apart;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u [<-|[]] [<-|[]] Ne;contradiction. }
assert(Keep:forall b len a,X b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a).
{ destruct Choice as[Miss|(r & I & W & Pair)].
- assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(mixed_miss_group s t hp log outer target kb ret X []
M H Base Al Fit J Cap Ro Q Table Addr (Group outer (proj1 Ro) ltac:(lia)) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) K Miss Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save.
- destruct(Each r I)as(Tr & Earlier & _).
pose proof(Floor (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as Hi.
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret X [] M H Fit J Cap Tr Q Pair K
(Group r (proj1 Tr) ltac:(lia)) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save. }
intros a [Inside|[-> | -> ]].
- apply(Keep post (w2n buf-w2n post));[right;right;auto|unfold segment_apart;lia|unfold contained_word;lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qz2bea.

Module Qz2beb.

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
Import list.
Import pan_commonProps.
Import Qz22b1 Qz255a Qz2b52 Qz1a55 Qz2b53 Qz22b4 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz1ebf Qzd57 Qz17 Qz1aa8 Qz1aa4 Qz60f Qz7e Qz115a Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz889 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz2be9 Qz2bea Qz2bbd Qz2bbe Qz2a1b Qz2bbb Qz9ec.
Theorem set_storage_located_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->

w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf y ->band_frame head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_band_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Body Bound Init Gap ltac:(lia) EndBuf Live)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
pose proof Save as(RX & Words).
pose proof RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(band_frame_trans head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal (@memory _ _) Frame:memory z=memory fin).
exact(selected_band en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected
(band_outer head en bs tab log buf Init Words) Lo Gap Room EndBuf ltac:(lia) Older A K T (fun _=>Query) Update a0 W).
Qed.

Theorem created_storage_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->

w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf y ->band_frame head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
destruct(created_band_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Addr Arg Body Bound Init Gap ltac:(lia) EndBuf Live)
as(en & fin & hp & outer & registry & count & _ & Save & Keep & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Keep Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof Save as(RX & Words).
pose proof RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(band_frame_trans head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal (@memory _ _) Frame:memory z=memory fin).
exact(selected_band en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected
(band_outer head en bs tab log buf Init Words) Lo Gap Room EndBuf ltac:(lia) Older A K T (fun _=>(or_intror(or_introl(or_intror Query)))) Update a0 W).
Qed.
End Qz2beb.

Module Qz2bec.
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
Import list.
Import pan_commonProps.
Import Qz1cc4 Qz22b1 Qz2812 Qz249f Qz24a4 Qz1f40 Qz280e Qz2292 Qz255b Qz1efc Qz1a55 Qz2704 Qz248f Qz1a59 Qz1a6b Qz24b1 Qz2b54 Qz1f39 Qz22a1 Qz2161 Qz1d6e Qz1f1f Qz2b57 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1a85 Qze5 Qz1ebf Qzd57 Qz45b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz1a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Import Qz2be7 Qz2beb Qz2bbd Qz2a1b Qz2bbb.
Theorem sstore_body_band sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
remaining_links h tx ->
runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
lo<=w2n stop ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf h ->
G h ->R h items ->
pinned_reads origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Packet Init Room EndBuf Initial Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(store_body_band sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init ltac:(lia) EndBuf Initial Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here (Gx & Pins & Mem & Pre) En Body Bound.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_ & Rows & _) & _);exact Rows.
- destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_ & Rows & _);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(storage_buffer_rows y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia) Ry)as Wy.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(read_indexes_state_frame x y bs tx eq_refl Ix)as Iy.
assert(Result:G z /\pinned_reads origin z bs tx msg /\
(runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->preserves_reservations y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(created_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Older Body Bound)as Post.
destruct(created_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position)
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz Post)).
- destruct(located_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz(set_storage_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz & Iz & Post).
refine(conj Gz(conj Iz (conj _ _))).
{ pose proof(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl (conj (Pre (RM x Gx) _ (proj1 Initial)) Mem))as Y.
destruct Position as[Position|Pos].
- exact(created_storage_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position)
Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y).
- exact(set_storage_located_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y). }
intro Rt;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
exact(preserve_reservations_trans x y z bs tx msg fence first (preserve_reservations_frame x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qz2bec.

Module Qz2bed.
Import Qzea5.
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
Import Qz1ef2 Qz1cc4 Qz21e4 Qz22b1 Qz2217 Qz1f40 Qz1d7c Qz20fd Qz1a55 Qz2704 Qz1a68 Qz248f Qz242d Qz1a59 Qz1a6b Qz1f39 Qz1d6e Qz1f1f Qz2b58 Qz1f42 Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qz46 Qze5 Qz1ba9 Qz1ebf Qzd57 Qz1192 Qz160d Qzf1e Qz17 Qz2ff Qz60f Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz51 Qz1a3 Qz160c Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Import Qz2640 Qz2be4 Qz2bbd Qz2bec Qz2a1b Qz1a59.
Theorem sstore_dispatch_band ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->w2n msg+176<=lo ->beacon_reads s bs tx msg ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->
cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
lo<=w2n stop ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Packet Seed Room EndBuf Initial Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(executing_stack_floor s ev rec(proj1 Live))as Lrec.
set(sel:=fun (_:word 64) (_:N)=>False).
assert(Own:runtime_tables_owning s bs tx msg fence first sel).
{ exact(runtime_subset s bs tx msg fence first sel _ (proj1 Initial) (fun _ _ H0=>False_rect _ H0)). }
refine(simple2_band_dispatch 85 (or_introl eq_refl) main sys s t ev rec head bs tx msg fence first region tab log buf (proj1(proj1 Live)) Path Fetch Ms Fr Gap Lrec Seed (proj2 Order) EndBuf _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(Hm:remaining_links h tx)by(exact(proj2(call_records_frame s h tx msg Eq)Marks)).
assert(Mode:created_key h bs tx msg fence first target \/Qz1ebf.separated_block_account_key bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Created). }
exact(sstore_body_band sel s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r tab region D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(lreach_reached _ _ _ _ A)) Safe Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep Mode PW (cache_placed_eq s h ws bs Eq Placed) Location Hm
(preserve_reservations_frame s h bs tx msg fence first Eq sel Own) ltac:(intros ? ? ? ? H0;contradiction) Packet Seed Room EndBuf (band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)
(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia) After Eq Rows)
(pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))) Older Above Eval Good End).
Qed.
End Qz2bed.

Module Qz2bee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cb5 BBCopy Qz2292 Qz1d7c Qz2063 Qz2397 Qz230d Qz2395 Qz2312 Qz2484 Qz22f5 Qz20cd Qz22bd Qz248e Qz22be Qz22c2 Qz1f41 Qz2218 Qz1f42 Qzd62 Qz3 Qz437 Qz160b Qz436 Qzd91 Qz1bf Qz46 Qzd8a Qz22 Qzd57 Qz1ad0 Qz17 Qz19a2 Qz90 Qz60f Qz7e Qz5 Qz1d Qz9ec Qz1175 Qz1830.
Import Qz2316 Qz2430 Qz248f Qz2493 Qz2497.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Import BBCopy Qz2390 Qz21c2 Qz2199 Qz1cba Qz21e4 Qz20c8 Qz21c5 Qz2565 Qz2589 Qz1a44 Qz21b4 Qz21b1 Qz24dc Qz21b3 Qz2316 Qz2097 Qz1d7c Qz2064 Qz2063 Qz223c Qz21a7 Qz24c9 Qz24cf Qz2430 Qz253d Qz24e2 Qz2456 Qz24f0 Qz24e4 Qz24ed Qz2395 Qz24e8 Qz247e Qz2312 Qz24e6 Qz247c Qz22ed Qz2482 Qz1f41 Qz21ae Qz25c0 Qz25c2 Qz1f55 Qzd62 Qzdb Qz3 Qz437 Qz160b Qz2da Qz13d2 Qz1403 Qz1b19 Qz436 Qzd91 Qz1bf Qz46 Qz1c5 Qz1c2 Qzd8a Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz1bed Qz1c9a Qz17 Qz90 Qz1b00 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1175.
Import Qz1a6b Qz2be2 Qz2bbd Qz2a1b Qz2bcd Qz1a55 Qz31c.
Import Qz2bed Qz2014.
Theorem sstore_body_band_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n(block_key_address bs)+64<=w2n log ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low Older Above Len After Key Kpl PL Layout
(((B & Xs) & Chain) & _)
Joint Fetch Call Saved.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as ReadFacts.
destruct Joint as(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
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
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
intros Seed Room EndBuf Initial.
exact(sstore_dispatch_band ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb tab region
D M Base Root Site Time U P Sponge Nib HeadPath Kpl PL Fr Gap Align L (proj1 Ix) (proj1 Saved ev Ev) G KeyGap After O BA Low Older
(proj1(proj2 Saved)) Above ReadFacts Key Work PW Placed Location Prefix Sep Rows Len Seed Room EndBuf Initial Fetch Call).
Qed.
Import ListNotations.
Theorem band_without_sstore input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Older Above Len Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=85))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(sstore_body_band_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Nib HeadPath KeyGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G) O BA Low Older Above Len After Key Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed LogBuf EndBuf Ia).
Qed.
End Qz2bee.

Module Qz2bef.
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
Import Qz1d6c Qz2565 Qz2233 Qz25d4 Qzd62 Qzdb Qz3 Qz1 Qzd91 Qz46 Qzd57 Qz17 Qz13a3 Qz2ff Qz2e4 Qz31f Qz7e Qzefa Qz1a70 Qz5 Qz67b Qz9fd Qz100d Qz25f4 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Import Qz843 Qz1aa7 Qz9ec Qz2bd0 Qzd6c Qzd6b Qz46 Qz2bbd Qz2bbc Qz2a1b Qz21c3 Qz2640 Qz2231 Qz19a2 Qz1bf9 Qzf0b.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_protected head region tab (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n bs ->message_warm_order x msg ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros M B At Here En Run Low (Ord & _) (_ & _ & Bt & Tk) Gap EndBuf (Own & Old).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).

set(X:=band_owns region bs buf).
set(O:=fun ptr size=>X ptr size \/message_table_regions bs pl rows n bo arr tx log builder fence first ptr size).
assert(RO:runtime_tables_owning y bs tx msg fence first O).
{ exact(combine_runtime_regions y bs tx msg fence first X _ (owning_state_frame x y bs tx msg fence first X eq_refl Own) RM). }
split.
- refine(runtime_subset z bs tx msg fence first X O _ (fun ptr size I=>or_introl I)).
refine(warm_address_regions y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) _ _ _ RO).
+ right;left;left;left;split;reflexivity.
+ right;left;right;split;reflexivity.
+ right;right;split;reflexivity.
- assert(Above:w2n tx<=w2n(table_address a)).
{ rewrite TA,(proj1 Links);change(w2n msg+176<=w2n(load_table(memory y)msg 152))in Ord;lia. }
pose proof(warm_event_older y z hp a _ bs tx Mx Hp Lim Row Low ltac:(lia) ltac:(lia) Above
(warm_address_event y z ev a _ v Fr Mx Act S168 Key Run))as Keep.
intros ptr W;rewrite Keep;[exact(Old ptr W)| |].
all: destruct W as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Warm.
End Qz2bef.

Module Qz2bf0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz1ef0 Qz22b1 Qz2564 Qz2566 Qz24bb Qz2186 Qz21b1 Qz225b Qz242d Qz1a59 Qz253a Qz253b Qz1f41 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz100d Qz1d.
Import Qz2565.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qz2bc2 Qz2bc1 Qz2bbe Qz2bbd Qz2a1b Qz2bbb Qz9ec Qzd6c Qzf17.
Theorem destruct_getter_protected input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B Eq Loc Order At Here En Run Bound Old.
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

pose proof(runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)as RM.
destruct(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)as(Own & Pre).
pose proof(band_outer head y bs tab log buf Seed Pre)as Sy.
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode)as(Kp & Kb).
destruct(account_band input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound RM Sponge key Kp Kb A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head y z bs tab log buf Pre Post)).
- destruct(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I)))as(Tx & Bl).
destruct(resident_account_band input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound RM Sponge key Tx Bl A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head y z bs tab log buf Pre Post)).
Qed.
End Qz2bf0.

Module Qz2bf1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz464 Qz1d6c Qz2564 Qz2566 Qz2233 Qz21b1 Qz2368 Qz212c Qz1f41 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz46 Qz22 Qzd57 Qz1192 Qz17 Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz1a3 Qz5 Qz100d Qz1d Qz4b.
Import Qz2565.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qzf17 Qz2be8 Qz2bbd Qz2bd4 Qz2a1b Qz9ec Qzdf9 Qzd6c.
Theorem alive_protected input ctxt s0 k sys (en z:S) ret lower bs pl rows n bo arr tx log buf msg fence first target head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout Ix Addr Mode Live Run.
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
assert(Mid:C y).
{ exact(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_introl(conj Kp Kb)) eq_refl
(runtime_msg_state_frame en x bs pl rows n bo arr tx log builder msg fence first eq_refl Layout) Seed Gap LBuf EndBuf
(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Live)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(band_operand head y _ bs tx msg fence first region tab log buf Seed ltac:(lia) EndBuf _ Mid).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem destruct_alive_protected input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz7e.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B At Here En Run Old.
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
exact(alive_protected input ctxt s0 k sys y z v lower bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w head region tab
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Seed Gap LBuf EndBuf (runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old) Run).
Qed.
End Qz2bf1.

Module Qz2bf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz1f1b Qz1cc4 Qz1d6f Qz1f0f Qzdb Qz3 Qz1ead Qz17ad Qz1 Qz2f4 Qz17e Qz1a85 Qz117a Qzd57 Qz17 Qzdfe Qz942 Qz944 Qz945 Qz19d Qz31f Qzeaf Qz7e Qz1eab Qz51 Qz5 Qz1181 Qz9ec Qz1eb3 Qz6b7 Qz1a2 Qz18f4.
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


Import Qz2ff Qzefd Qz1a51 Qz46 Qz6b0 Qz15f0 Qz1172 Qzd6c Qzd66 Qzefa Qz9fd Qz889 Qz2a1b Qz2bbb Qz1edc Qz1227 Qz67b Qzd6b Qz162.
Theorem clear_prefix_band {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first root buf:
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed en bs root ->88<=w2n bs ->w2n buf<=w2n tx ->
reached clear_storage en storage_clear_delete_call caller ->
band_frame en caller bs root log buf.
Proof.
intros Map (Ready & Reads & Floor & Linked) Order Key High After (_ & _ & Bt & Tk) Low EndBuf At.
set(P:=fun s=>band_frame en s bs root log buf).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Old a A;rewrite(f_equal fst Data:memory t=memory s);exact(Old a A). }
assert(Seed:P en)by(intros a A;reflexivity).
assert(Range:forall a,protected_band bs root log buf a ->w2n bs<=w2n a /\w2n a+8<=w2n tx /\
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a)).
{ intros a [Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site storage_clear_delete_call=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en storage_clear_delete_call caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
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
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables & Indexes & Ordered & Links & _).
pose proof(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl (conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
pose proof(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter)as Arg.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first spec tab (proj1 Tz) Member Field)
as(hp & row & H & Hi & Id & _ & R & _).
pose proof(proj1(proj2(proj2 Tz))spec tab Member Field)as Above.
subst tab.
pose proof(ready_segments_below z hp row (table_address row) 88 R (or_introl(conj eq_refl eq_refl)))as Top.
set(X:=fun b len=>b=bs /\len=w2n tx-w2n bs).
assert(A:apart_from X row).
{ intros b len c n0 [-> ->] Seg;pose proof(reusable_segment_above_address z hp row c n0 R Seg).
unfold segment_apart;lia. }
intros a B;destruct(Range a B)as(L & U & _).
refine(eq_trans _ (Live a B)).
exact(reusable_set_segment z t hp row (block_key_address bs) (n2w 1) ret R H Hi (path_mapped _ _ _ _ Map Entered) T Arg V Run bs (w2n tx-w2n bs) a
Low ltac:(lia) ltac:(lia) (proj1(apart_as_segments X row)A _ _ (conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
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
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros a B;exact(eq_trans(Words a(proj2(proj2(Range a B))))(Live a B)).
Qed.
End Qz2bf2.

Module Qz2bf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qz256a Qz2170 Qz254e Qz2a1b Qz2bbb Qz3 Qz1edc Qz1 Qz46 Qzd57 Qz17 Qz7e Qzd6c Qz1a51 Qz5 Qz67b Qz9fd Qz9ec Qz162 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Theorem journal_write_band {F}(s t:state 64 F)bs (tx:word 64) log hp target key ret tab buf:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->
outer_seed s bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(table_address target) ->
((exists val,mixed_query s hp target key /\has_word s(strlit "value")val /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(exists root start n,mapped start /\reached root start(function_body guestFn_jdel)s /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
band_frame s t bs tab log buf.
Proof.
intros M H Fit J Cap Tr T K (_ & _ & Bt & Tk) Low Gap After EndBuf Upper Run.
assert(OH:w2n(table_address target)<=w2n hp).
{ pose proof(ready_segments_below s hp target (table_address target) 88 (proj1 Tr) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+journal_bytes):word 64)).
assert(Post:w2n post=w2n log+journal_bytes)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun (b:word 64) len=>(b=log /\len=journal_bytes) \/(b=bs /\len=w2n log-w2n bs) \/ (b=post /\len=w2n buf-w2n post)).
assert(Size:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,reusable_instance_ready s hp r ->w2n tx<=w2n(table_address r) ->reusable_instance_group s hp X [r]).
{ intros r R Above;split.
- intros q [<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(reusable_segment_above_address s hp r c n R Seg).
unfold segment_apart;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u [<-|[]] [<-|[]] Ne;contradiction. }
assert(Keep:forall b len a,X b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a).
{ destruct Run as[(val & Q & V & Run)|(root & start & n & Ms & At & N & Run)].
- destruct(mixed_jset_group s t hp log target key val ret X [] M H Fit J Cap Tr Q T K V
(Group target (proj1 Tr) Upper) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save.
- destruct(jdel_group root start s t hp log target key n ret X [] Ms At H Fit J Cap N Tr T K
(Group target (proj1 Tr) Upper) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & Save);exact Save. }
intros a [Inside|[-> | -> ]].
- apply(Keep post (w2n buf-w2n post));[right;right;auto|unfold segment_apart;lia|unfold contained_word;lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qz2bf3.

Module Qz2bf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qz2bf3 Qz22b1 Qz2a1b Qz2bbb Qz242d Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qz1a85 Qzd57 Qz17 Qz2ff Qz7e Qzefa Qzf11 Qz1a3 Qz5 Qz9fd Qz1d Qz9ec Qz6b0 Qz1175 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.

Theorem account_journal_band (start en s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1d.entry_call start commit en ->has_word en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->readable_key bs tx msg fence first s key ->
Rows s ->outer_seed s bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->band_frame s t bs root log buf.
Proof.
intros Rows M Before Low After At Addr Site Run Fields Read R Seed Base Fit Above EndBuf.
destruct R as(prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & _) & _).
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & Gr & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(commit_jset_operands en s tx Code Site Ts)as(tab & arg & value & Dom & Slot & T & K & V).
pose proof(modify_state_commit_journal_key en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
destruct(O hp rn H N 16 (or_introl eq_refl))as(r & Sr & Tr & _).
assert(Ar:table_address r=tab)by(rewrite Slot in Sr;injection Sr;auto).
subst tab.
refine(journal_write_band s t bs tx log hp r key ret root buf
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Site)) H Lim J Cap Tr T K Seed Base Fit Above EndBuf ltac:(lia)
(or_introl(ex_intro _ value(conj _ (conj V Run))))).
destruct Read as[Sep|Created].
2:{ left;right;exact(created_key_row s bs tx msg fence first key spec hp r Created Member eq_refl Slot H (proj1 Tr)). }
destruct(row_binding_member s tx tx_rows fresh spec Bind Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(reusable_address_unique s hp hp r actual (proj1 Tr)(proj1(proj1 Gr actual I)));
pose proof(proj2 Field)as B;change(gas_cell s tx 16=Word(table_address actual))in B;rewrite Slot in B;now injection B).
subst actual;change(table_bytes r=20)in Bytes.
destruct Sep as[Small|High].
- left;right;pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(SmallKey:w2n key+table_bytes r+7<=w2n(table_address r))by lia.
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Layout End Al (or_introl SmallKey))).
- right;rewrite Bytes;exact High.
Qed.

Theorem directory_journal_band (start s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
mapped start ->reached Qz1d.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")address ->has_word s(strlit "key")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
outer_seed s bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n address ->
band_frame s t bs root log buf.
Proof.
intros M At Run T K (prior & (rn & N & _ & D & _) & _) Seed Base Fit Above EndBuf Floor.
destruct D as(hp & outer & registry & _ & _ & Id & (_ & _ & _ & _ & H & Lim & J & Cap & (Tr & _) & _) & _).
subst address.
exact(journal_write_band s t bs tx log hp outer key ret root buf
(path_mapped _ _ _ _ M At) H Lim J Cap Tr T K Seed Base Fit Above EndBuf Floor
(or_intror(ex_intro _ _ (ex_intro _ _ (ex_intro _ rn (conj M(conj At(conj N Run)))))))).
Qed.
End Qz2bf4.

Module Qz2bf5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz1ef1 Qz1cc4 Qz2276 Qz22b1 Qz256c Qz23fd Qz242d Qz1d6e Qz1f1f Qz2272 Qzdb Qz3 Qz18f2 Qz1eaf Qz1 Qz1a85 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz7e Qz115a Qz50 Qz51 Qz65a Qz1eb5 Qz1eb4 Qzd6c Qz1705 Qz5 Qz9fd Qz1d Qz9ec Qz6b7 Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qz18f4.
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



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2bbe Qz2bf4 Qz2bbb Qz2a1b.
Theorem commit_journal_protected (start en t:S) floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca root buf:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached Qz1d.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->read_indexes u bs tx ->transaction_fields_after_record u tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
outer_seed u bs root ->Rows v /\Cache v /\band_frame u v bs root log buf) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->readable_key bs tx msg fence first en ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
outer_seed en bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame en t bs root log buf.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run Seed BsLow GapKey Above EndBuf.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
readable_key bs tx msg fence first st ca /\Rows st /\Cache st /\band_frame en st bs root log buf).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(created_key_keep u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
split;[|intros q B;rewrite E;exact(Bu q B)].
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(account_journal_preserves start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
pose proof(account_journal_band start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf ca
M Before Low After At Addr Visit Eval Ordered Read Ru (band_outer _ _ _ _ _ _ Seed Bu) BsLow GapKey Above EndBuf)as Bw.
pose proof(band_frame_trans _ _ _ _ _ _ _ Bu Bw)as Bv.
destruct Read as[Sep|Created].
+ assert(Supported:forall z hp row key,has_word u(strlit "key")key ->
reached jset u (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv (conj Cv Bv))))))).
+ destruct(creation_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(created_key_keep u v _ _ _ _ _ _ Own Created))(conj Rv (conj Cv Bv))))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval (band_outer _ _ _ _ _ _ Seed Bu))as(Rv & Cv & Bw).
split;[|exact(conj Rv(conj Cv(band_frame_trans _ _ _ _ _ _ _ Bu Bw)))].
destruct Read as[Sep|Created];[now left|right].
refine(created_key_keep u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 (conj C0 (fun q _=>eq_refl)))))))))as(_ & _ & _ & _ & _ & _ & _ & Result).
exact Result.
Qed.
End Qz2bf5.

Module Qz2bf6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1f1b Qz1cc4 Qz2573 Qz2574 Qz2575 Qz2576 Qz2577 Qz1d6f Qz242d Qz1f1f Qzd62 Qzdb Qz3 Qz17a7 Qz1ead Qz1 Qz2527 Qz1a85 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz1eb3 Qz6b7 Qz6b0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz2bbe Qz2bf2 Qz2a1b Qz2bbb Qz2bf4.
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



(* Also used by the direct destroy_storage call in the child prelude,
   where there is no enclosing modify_state_commit. *)
Theorem clear_protected start u t ret L ws item kb root:
mapped start ->reached Qz1d.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
outer_seed u bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run Seed Low Above EndBuf.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall a b:S,memory_globals b=memory_globals a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte (Ra & Ca);split.
- refine(operand_rows a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- exact(cache_data_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(returning_storage_clear_cut u t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros q B;now rewrite(f_equal fst Early:memory t=memory u).
- assert(Pre:P caller).
{ refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(scan_mark_layout x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered) Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).

pose proof Init as(Ready & Reads & Floor & Links).
destruct(indexed_storage_clear_reached_call_with_message u caller storage_clear_delete_call(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
pose proof(indexed_transfer_tables_same_data caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:gas_cell z tx 32=gas_cell u tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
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
pose proof(clear_prefix_band u caller bs pl rows n bo arr tx log builder msg fence first root buf
Map Init Order Key KeyGap After Seed Low EndBuf At)as Bc.
assert(Bz:band_frame u z bs root log buf).
{ intros q B;rewrite(f_equal (@memory 64 _) Entry:memory z=memory caller);exact(Bc q B). }
pose proof(directory_journal_band start z last value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L root buf addr
M Path Eval T K Rz (band_outer _ _ _ _ _ _ Seed Bz) Low KeyGap Above EndBuf ltac:(lia))as Bl.
intros q B;rewrite(f_equal (@memory 64 _) Exit:memory t=memory last).
exact(eq_trans(Bl q B)(Bz q B)).
Qed.
Import Qz2bf5 Qz2578.
Theorem commit_protected start u t ret ca L ws item kb root:
mapped start ->reached Qz1d.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->readable_key bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
outer_seed u bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order High After (RM & Index & Floor & All) Key Ru Cu Arg Read Run Seed Low Above EndBuf.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(commit_journal_protected start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf
M Visit ltac:(lia) Base Span Gap Ru Cu _ (path_mapped _ _ _ _ M Visit) RM Index Floor All Order Key Before After J Cap Arg Read Run Seed Low High Above EndBuf).
intros x y v Site R I F Links Installed Rx Cx Eval Sx.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval)as(Ry & Cy).
refine(conj Ry(conj Cy _)).
exact(clear_protected start x y v L ws item kb root M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval Sx Low Above EndBuf).
Qed.
End Loss.
End Qz2bf6.

Module Qz2bf7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qz1cc4 Qz2223 Qz226f Qz221e Qz24bf Qz22b1 Qz24c1 Qz2578 Qz2579 Qz2564 Qz2420 Qz2566 Qz2345 Qz21b1 Qz242d Qz221d Qz2275 Qz2222 Qz1a59 Qz1f41 Qz257a Qz257c Qz2272 Qz2157 Qzd62 Qz3 Qz1eb6 Qz1 Qz12c7 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz12f9 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz18f4 Qz1eb8 Qz1ec3.
Import Qz2565.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qzd8a Qz21b3 Qz162 Qzdb Qz2bf6 Qz2bc1 Qz2bc2 Qz2bbe Qz2bbd Qz2bbb Qz2a1b Qz2bbc Qzf0b Qz1192 Qz1cb5 Qz46 Qz22b1 Qz253b.
Theorem transfer_protected input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient root region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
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
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,active_child origin ev) ->
outer_seed en bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning en bs tx msg fence first(band_owns region bs buf) ->
runtime_tables_owning fin bs tx msg fence first(band_owns region bs buf) /\
band_frame en fin bs root log buf.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Good (ev & Ev) Seed0 BaseBs Above EndBuf Rt.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>band_frame en x bs root log buf /\ Step x /\ R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qz1cc4.cache_prefix origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qz12f9.witness_cache_after_workspaces start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin).
2:{ destruct Done as(Band & _ & _ & W);exact(conj(proj1(proj2 W _ Rt))Band). }
apply(transfer_heap_keys en fin P value M (conj (fun q _=>eq_refl)(conj Initial(conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Bx & Old & Tables & Word);split.
{ intros a A;rewrite(f_equal fst Same:memory y=memory x);exact(Bx a A). }
split.
{ apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x (_ & _ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My (Bx & Old & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
{ intros a A;destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
destruct Tables as(hp' & os & fs & wm & Ptr' & _ & _ & _ & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,Ptr';rewrite Ptr in Ptr';injection Ptr' as <-.
destruct Seed0 as(_ & _ & Bt & Tk).
rewrite Below;[exact(Bx a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte (fun a _=>Below a) Upper)
Sponge (proj1(Work ws item Prefix)) Before After Rows Cache). }
split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(transfer_trans en x y bs tx msg fence first Word (conj _ (relocation_heap x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(covered_frame x y tx msg hp top Ptr Pt (proj1 Span)
Dom Byte (marked_links x tx Links) _).
exact(record_frame_heap x y bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
Ptr Dom Byte (fun a _=>Early a)).
- intros site args Here x body ls rt r y At (Bx & Old & Tables & Word) Enter Run Flow.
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
split.
{ assert(Bz:band_frame en z bs root log buf)by exact Bx.
pose proof(band_outer _ _ _ _ _ _ Seed0 Bz)as Sz.
pose proof(Oz _ Rt)as Rz.
pose proof(proj1 Tz)as RM.
pose proof(proj1(proj2 Tz))as Ix.
apply(band_frame_trans en z y bs root log buf Bz).
destruct Safe as[Sep|New].
- assert(Mode:lookup_key z bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key (conj RM Ix) Small)|now left]. }
destruct(key_facts_of_lookup z bs tx key Ix Mode)as(Kp & Kb).
exact(proj2(account_band input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Kp Kb Addr Rz Sz High ltac:(lia) EndBuf)).
- destruct(created_key_reads z bs tx msg fence first key New Ix)as(Tx & Bl).
exact(proj2(resident_account_band input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Tx Bl Addr Rz Sz High ltac:(lia) EndBuf)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(transfer_getter_layout input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time (Work ws item Prefix) Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Bu & Old & Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
assert(Both:band_frame u last bs root log buf /\Step last).
{ pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,has_word u(strlit "addr")key /\readable_key bs tx msg fence first u key).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)]. }
destruct Addr as(key & A & Read).
split.
{ destruct(destruct_common_rows origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & L & Placed & Gap & Rest & Prefix).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
destruct(Old ws item L Placed Gap Rest Prefix)as(Rows & Cache).
exact(commit_protected bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb root
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run
(band_outer _ _ _ _ _ _ Seed0 Bu) BaseBs Above EndBuf). }
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run). }
split;[exact(band_frame_trans en u last bs root log buf Bu (proj1 Both))|split;[exact(proj2 Both)|]].
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz2bf7.

Module Qz2bf8.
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
Import Qz1e66 Qz1d6c Qz2564 Qz2566 Qz2437 Qz226a Qz24bd Qz242d Qz1a59 Qz1f41 Qz257d Qz109f Qz1502 Qzd59 Qzd62 Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz1bf Qz46b Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz17 Qzdfe Qz2ff Qz60f Qz9e5 Qz19d Qz31f Qz1db0 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec Qz6b7.
Import Qz2565.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Import Qz2bf7 Qz2bbd Qz2bbe Qz2bbb Qz2a1b Qz21b3 Qzd8a.
Theorem move_packet_protected input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,active_child origin ev) ->
outer_seed anchor bs tab ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf en ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Packet Ev Seed Low Above EndBuf (Own & Bx).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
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
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(AboveKey:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(transfer_protected input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient tab region
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0 Packet Ev (band_outer _ _ _ _ _ _ Seed Bx) Low Above EndBuf Own)as(Rt & Post).
exact(conj Rt(band_frame_trans _ _ _ _ _ _ _ Bx Post)).
Qed.

Theorem destruct_move_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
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
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
outer_seed anchor bs tab ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf x ->
band_state anchor bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Good Seed Low Above EndBuf Band.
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
exact(move_packet_protected input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w anchor region tab
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Good (ex_intro _ ev (proj1(proj1(proj1(proj2(proj2 B)))))) Seed Low Above EndBuf
(band_state_frame anchor x y bs tx msg fence first region tab log buf eq_refl Band)).
Qed.
End Qz2bf8.

Module Qz2bf9.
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
Import Qz1d6c Qz2bbd Qz2565 Qz2226 Qz2260 Qz257f Qz2580 Qz21e7 Qz222b Qz21b3 Qz2a1b Qz2bbb Qz24c5 Qz242d Qz1a59 Qz24cd Qz1f41 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz46 Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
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
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Low EndBuf (R & _) (Rx & Old).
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
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Path.
pose proof(proj1(proj1 Good) ev Ev)as Res.
split.
- refine(saved_emitter input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Path Fr Ex Packet Res Header _ Call _ R).
intros owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
- apply(band_frame_trans head x z bs tab log buf Old).
intros q W.
destruct Seed as(_ & _ & BaseTab & Key).
assert(LowQ:w2n q+8<=w2n tx).
{ destruct W as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
destruct Rx as(hp & os & fs & wm & H & _ & Max & _ & T & F & G & Top & _).
refine(emitter_older_word input ctxt initial k y z ev hp v q D M0 Path Fr Ex H Max ltac:(lia) _ Call).
refine(separated_vector_frame s y ev rec l q Packet Fr Slot Header _ _).
+ change(w2n hp<=scratchStart)in Max;lia.
+ intros data cap Data Size Small Heap.
destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia.
Qed.
End Qz2bf9.

Module Qz2bfa.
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
Import Qz2bbc Qz2bbd Qz221e Qz2264 Qz2563 Qz2226 Qz2a1b Qz2bbb Qz1a59 Qz1f4f Qz101c Qz319 Qzdb Qz3 Qz2a5 Qz1afd Qz352 Qz46 Qze5 Qz1b09 Qzd8a Qz1c2b Qz1c14 Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b90 Qz19b7 Qzd6c Qz5 Qz657 Qz100d Qz9ec Qz152 Qzda Qz162 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Open Scope N_scope.

Import ListNotations.

Theorem deletion_call_protected {F}(s h x t:state 64 F) ev rec tail bs tx msg fence first hp site args body ls rt ret head region root log buf:
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
preserves_reservations s x bs tx msg fence first ->
band_state head bs tx msg fence first region root log buf x ->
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
band_state head bs tx msg fence first region root log buf t.
Proof.
intros Seed Lower EndBuf Pres (Rx & Old) M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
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
pose proof Heap as(cursor & P & Lo & Max & Ax).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py Ax))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

pose proof Rx as(h0 & os & fs & wm & Ptr & _ & _ & Bt & Tf & Fm & Mf & Fh & _).
unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
assert(Frame:forall a,w2n a+8<=w2n tx \/frozen_lookup x cursor bs tx msg(band_owns region bs buf)a ->memory t a=memory x a).
{ intros a A.
refine(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py _)) _).
- destruct A as[L|Fz];[lia|exact(frozen_lookup_below x cursor bs tx msg fence first _ Rx P a Fz)].
- intros data len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) data len Seg)as(O & Above).
destruct A as[LowA|(old & fresh & warm & L1 & L2 & L3 & Gr & A)];[lia|].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ (Pres owns Rt) O Above)as(h1 & old' & fresh' & warm' & H1 & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x cursor r)by(intros r InRow;exact(proj1(proj1 Gr r InRow))).
assert(E1:old=old').
{ apply(equal_memory_rows x x cursor h1 bs _ _ _ eq_refl L1 B1);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact InRow. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x cursor h1 tx _ _ _ eq_refl L2 B2);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact InRow. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x cursor h1 msg _ _ _ eq_refl L3 B3);intros r InRow;[apply Rl|apply Ready];apply in_or_app;right;exact InRow. }
subst old' fresh' warm'.
exact(Apart a A).
}
split.
- refine(reserved_tables_across_layout_frame x t bs tx msg fence first cursor top _ Rx P Pt Al (conj More Cap) _ _ D Byte _).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ intros o f w O F0 W G a A;apply Frame;right;exists o,f,w;auto.
- apply(band_frame_trans head x t bs root log buf Old).
intros a A;apply Frame;left.
destruct Seed as(_ & _ & BaseTab & Key).
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qz2bfa.

Module Qz2bfb.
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
Import Qz1d6c Qz2bfa Qz2bbd Qz2261 Qz2565 Qz2226 Qz2260 Qz257f Qz222b Qz1a44 Qz21b3 Qz2a1b Qz24c9 Qz24c5 Qz24c7 Qz242d Qz1a59 Qz24cd Qz1f41 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1181 Qz100d Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_delete_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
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
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Lower EndBuf Old.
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
exact(deletion_call_protected s h x z ev rec tail bs tx msg fence first hp site args body ls rt v head region tab log buf
Seed Lower EndBuf Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qz2bfb.

Module Qz2bfc.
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

Import Qz9ff Qz2bef Qz2bf0 Qz2bf1 Qz2bf8 Qz2bf9 Qz2bfb Qz2be4 Qz2bbd Qz2bd4 Qz2233 Qz2226 Qz2a1b Qz9ec Qz19a2 Qzf0a Qzefc Qzd8a Qzd6c.
Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_protected input ctxt s0 k sys t lower root stack ev rec tail l a b head region tab:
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
outer_seed head bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
let C:=band_state head bs tx msg fence first region tab log buf in C s ->C t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Seed Low High Above EndBuf C Initial.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(simple2_band_dispatch 255 (or_intror(or_introl eq_refl)) main sys s t ev rec head bs tx msg fence first region tab log buf
(proj1 St) Site Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Seed (proj2 Order) EndBuf _ Run).
intros h y r Hit Eq Eval Good.
change(reached main sys opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1 St))).
enough(Done:Step y /\C y)by exact(proj2 Done).
refine(destruct_flow h y ev (fun u=>Step u /\C u) r lower (path_mapped _ _ _ _ M Hit) Ev Fr _ _ _ Eval Good End).
- intros x z Mx Move (Old & Bx);split.
+ exact(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+ exact(band_operand head x z bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Move Bx).
- intros site f args x body ls rt v z Name At Here (Old & Bx) En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
split.
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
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
}
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet (proj1(proj1 St)))
as(ws & item & items & Placed & Gap0 & Rows & Prefix).
destruct(Old ws item items Placed Gap0 Rows Prefix)as((_ & (_ & _ & _ & _ & _ & R & _) & _) & _);exact R. }
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct(destruct_warm_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh Bh At Here)as(Bal & _).
assert(W:message_warm_order x msg).
{ destruct(proj1(proj2(proj2 B)))as(_ & _ & (p & A & B0 & _) & L1 & L2).
destruct(proj1(proj2(proj2 Bal)))as(_ & _ & (q & A' & B' & _) & L1' & L2').
unfold message_warm_order;rewrite <-L1',<-L2',<-A',<-B',A,B0,L1,L2;exact(proj1 Orders). }
exact(destruct_warm_protected s bs pl rows n bo arr tx log buf msg fence first Before After head region tab h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call Low W Seed High EndBuf Bx).
+ exact(destruct_alive_protected input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia) EndBuf RM Mh Bh At Here En Call Bx).
+ exact(destruct_getter_protected input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia) EndBuf RM Mh Bh Eq Loc Order At Here En Call Bound Bx).
+ exact(destruct_move_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old Packet Seed Low Above EndBuf Bx).
+ exact(destruct_emit_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed (proj2 Order) EndBuf Initial Bx).
+ exact(destruct_delete_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed (proj2 Order) EndBuf Bx).
- split;[|exact(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Sites.
End Qz2bfc.

Module Qz2bfd.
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
Import Qz31c Qz2bfc Qz2bbd Qz2a1b Qz2bcd.
Import ListNotations.
Theorem band_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->88<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Seed Low High Above EndBuf Initial.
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
exact(destruct_protected s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak head region tab D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Fetch Call Seed Low High Above EndBuf Initial).
Qed.

Theorem band_without_destruct input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
88<=w2n bs ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Orders Good Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=255))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
exact(band_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx x en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed Low KeyGap LogBuf EndBuf Ia).
Qed.
End Qz2bfd.

Module Qz2bfe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz29ab Qz2245 Qz29a9 Qz2316 Qz225a Qz21c1 Qz28c3 Qz2322 Qz223e Qz223d Qz1f41 Qz2244 Qzd62 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qzd8a Qz113c Qz1c39 Qz1c32 Qzd57 Qz2f0 Qz45b Qz1c3b Qz45f Qzf42 Qz191 Qz17 Qz946 Qz971 Qzdfe Qz2ff Qz60f Qz1911 Qzf54 Qz7e Qz9ff Qz50 Qz51 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz5f Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz2bbd Qz2bd4 Qz2bc3 Qz2bbb Qz2a1b Qz21c6.
Lemma band_refund {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
refund_path x y ->band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Path.
induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(band_operand head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Op).
- exact(band_stack stmt x y ev rec fuel r head bs tx msg fence first region tab log buf Seed Gap EndBuf Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
refine(band_low head x y bs tx msg fence first region tab log buf Seed Gap EndBuf D Bt _ Low).
intros k I;apply Keys;cbn in I;repeat destruct I as[<-|I];try discriminate;contradiction.
- intro R;exact(J(IH R)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_band_exit head region tab input ctxt s0 k sys lower h t f0 r ev rec kb:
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
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
outer_seed head bs tab ->w2n buf<=w2n tx ->
let W:=band_state head bs tx msg fence first region tab log buf in
(forall pre rr,evaluate(started_prefix(function_body f0),h)=(rr,pre) ->launch_flow rr ->
Live ev rec (ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Outer EndBuf W Write Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->W pre ->rejection_tail pre t ev ->
W t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(band_refund head pre t bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Path L)|].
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
{ apply(band_state_frame head mid t bs tx msg fence first region tab log buf (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre LiveP (Write pre None Run I LiveP) (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP (Write t _ Early eq_refl LiveP)(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP (Write pre None Run I LiveP) (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End Qz2bfe.

Module Qz2bff.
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
Import Qzd6b Qz1cba Qz2579 Qz29a9 Qz21b1 Qz1a59 Qz1f41 Qz2157 Qzd62 Qz16f4 Qzd57 Qz260 Qz1ccc Qz11fa Qz14f4 Qzdea Qz5 Qz67b Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2bbd Qz2bbb Qz2a1b Qz46 Qz9ec.
Lemma world_launch_band (start origin x z:S) region tab hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
outer_seed origin bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state origin bs tx msg fence first region tab log buf x ->
band_state origin bs tx msg fence first region tab log buf z.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (_ & _ & Bt & Tk) High EndBuf (Rx & Old).
pose proof(Keep ws item (proj1 Cache))as Mem.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- refine(layout_reservations x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ _ Rx).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros a A;rewrite Mem;[exact(Old a A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2bff.
