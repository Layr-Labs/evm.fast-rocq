From Candidate Require Import ProofBatch0044 ProofBatch0045 ProofBatch0091 ProofBatch0100 ProofBatch0101 ProofBatch0102 ProofBatch0089 ProofBatch0095 ProofBatch0094 ProofBatch0097 ProofBatch0082 ProofBatch0092 ProofBatch0075 ProofBatch0096 ProofBatch0081 ProofBatch0000 ProofBatch0066 ProofBatch0076 ProofBatch0034 ProofBatch0072 ProofBatch0053 ProofBatch0013 ProofBatch0002 ProofBatch0065 ProofBatch0038 ProofBatch0004 ProofBatch0064 ProofBatch0078 ProofBatch0071 ProofBatch0093 ProofBatch0088 ProofBatch0083 ProofBatch0011 ProofBatch0069 ProofBatch0056 ProofBatch0051 ProofBatch0067 ProofBatch0010 ProofBatch0062 ProofBatch0058 ProofBatch0057 ProofBatch0040 ProofBatch0039 ProofBatch0006 ProofBatch0054 ProofBatch0021 ProofBatch0014 ProofBatch0012 ProofBatch0048 ProofBatch0007 ProofBatch0003 ProofBatch0084 ProofBatch0031 ProofBatch0024 ProofBatch0059 ProofBatch0085 ProofBatch0035 ProofBatch0055 ProofBatch0080 ProofBatch0063 ProofBatch0023 ProofBatch0030 ProofBatch0001 ProofBatch0022 ProofBatch0036 ProofBatch0074 ProofBatch0087 ProofBatch0099 ProofBatch0027 ProofBatch0098 ProofBatch0009 ProofBatch0060 ProofBatch0042 ProofBatch0025 ProofBatch0052 ProofBatch0043 ProofBatch0077 ProofBatch0029 ProofBatch0073 ProofBatch0068 ProofBatch0032 ProofBatch0050 ProofBatch0041 ProofBatch0070.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.list.src Require list.
From Stdlib Require List.

Module Qz2600.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz2486 Qz2572 Qz25fc Qz25fe Qz2577 Qz1f4b Qz2233 Qz21ad Qz235a Qz1bf4 Qz2084 Qz2228 Qz182c Qz22ec Qz25ff Qz1f50 Qz2273 Qz1f1e Qz1f39 Qz1f3a Qz8b7 Qz1b08 Qz3 Qz138d Qz189f Qz44f Qz1684 Qz200f Qz1f4a Qzd7b Qz1a9 Qz4a Qz1376 Qz8b1 Qzd52 Qz133e Qz18 Qz1374 Qz136c Qz5d5 Qz81 Qz129a Qz1981 Qz5 Qz1e Qz8f2 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem created_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->created_target s ev bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof Target as(pm0 & addr0 & P0 & C0 & K0 & Linit).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))
as(cm & target & Ptr & Cell & SlotSafe & Account).
rewrite Ptr in P0;injection P0 as <-;rewrite Cell in C0;injection C0 as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(active_cell_shape_hp s ev rec hp _ (full_pair s ev rec Full) Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(allocated_packet_ranges s bs tx msg fence first ev rec tail hp Hp C (Res ev E) _ _ Old))|].
exists(packet_allocations s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae);destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.
End Qz2600.

Module Qz2601.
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
Import Qz2152 Qz1ef9 Qz1f0a Qz1c13 Qz1f38 Qz2113 Qz211a Qz22f8 Qz2121 Qz2120 Qz211c Qz1f1e Qz2151 Qz17c Qz1 Qz156b Qz156e Qz1669 Qz184e Qz4a Qzd52 Qz1521 Qz1ba Qz18 Qzed2 Qze99 Qze97 Qz5 Qzc08 Qz146c Qz16d9 Qz159.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem mixed_selected_cache {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret ws item:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists next,(inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item) /\
(forall r,List.In r items ->exists q,List.In q next /\table_address q=table_address r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\table_address q=hp).
Proof.
intros Cache Placed Gap RMt M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(write_cache_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb Cache Placed Gap Ext Lay)as(Gr & Bounds).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & BE & _).
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))
by exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (storage_selection_and_write,s) (proj1 M) eq_refl _ _ Run).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (src::items)(row::rest)
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep _ _ _).
+ apply(group_sub t stop owns(src::row::(items++rest)));[|exact Gt].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (row::rest) active
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep Gt _ _).
* intros m Im;exists m;auto.
* intros a m [<-|Ia] Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(remove_spec _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(table_address a=table_address r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply remove_spec;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(hit_ordered s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I))))) Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After) Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite frame_slot_offset in Two by(change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia);lia.
Qed.
End Qz2601.

Module Qz2602.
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
Import Qz22f8 Qz3 Qz1 Qz11a1 Qzf80 Qz11b0 Qzed5 Qz11a2 Qzf7f Qz1466 Qz1464 Qz18 Qzee1 Qzf82 Qze94 Qz5 Qz68b Qzc08 Qz1467 Qz159 Qzc06 Qzebc Qz11a8 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem valued_set_high_key {F}(s t:state 64 F)hp r key w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let bits:=(n2w size*n2w 8)%w in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->owned_terminal_table s tab bits owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(Qzed5.relocated_row r hp nodes order)) /\
owned_terminal_table t tab bits owns.
Proof.
intros a tab size bits (Ready & Shape) Heap Al Lim High KeyFit M T K V Own Owned Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qzc08.table_stride r)key size).
{ split;[right;auto|apply(moved_query_regions tab (array_keys a) (array_nodes a) (array_order a) (array_capacity a) (Qzc08.table_stride r) key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
split;[exact(public_set_high_key s t hp r key (Word w) ret (conj Ready Shape) Heap Al Lim High KeyFit M T K V Run)|].
pose proof(proj2 Q)as Sep.

destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{
exact(empty_set_terminals s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=array_capacity a).
pose proof(row_records s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- exact(growing_set_terminals s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(g_nongrowing_row_terminals s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as(_ & Out);exact Out.
Qed.

Theorem mixed_publish_registered_table {F}(s t:state 64 F)hp outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top row,(row=outer /\top=hp \/exists nodes order,row=relocated_row outer hp nodes order /\heap_ptr_at t top /\aligned 3 top) /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width (ns & next & N & End & Rows) Run.
assert(Old:owned_terminal_table s(table_address outer)bits(registered_storage_table(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r & In & Ptr & Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:registered_storage_table(src::prior)(table_address src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Key|[High EndKey]].
{ exact(publish_registered_table s t hp outer src prior key ret Ready H Al Fit Key M T K V Width
(ex_intro _ ns(ex_intro _ next(conj N(conj End Rows))))Run). }
destruct(valued_set_high_key s t hp outer key(table_address src)ret (registered_storage_table(src::prior))
Ready H Al Fit High EndKey M T K V New Old Run)as([R|(nodes & order & top & P & A & R)] & Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(indexed_values_of_terminals t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(indexed_values_of_terminals t top _ _ R Post).
Qed.
End Qz2602.

Module Qz2603.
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
Import Qz22f8 Qz2290 Qz3 Qz1 Qzd52 Qz1475 Qz18 Qz11ab Qz11a9 Qze99 Qz5 Qz670 Qzc08 Qz159 Qzeed Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_journal_linked_table_frame {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n log journal_bytes ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away [Q|[High End]] M T K V Run.
- exact(journal_linked_table_frame s t hp log outer key value ret Row H Fit Bound J Cap Away Q M T K V Run).
- exact(scratch_journal_frame s t hp log outer key value ret Row H Fit Bound J Cap Away High End M T K V Run).
Qed.

Theorem mixed_journal_linked_table_peers {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->
truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(mixed_journal_linked_table_frame s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
as(top & row & P & A & Size & Id & Width & Done & Sep & Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,instance_segments peer b n ->apart_from(fun c len=>c=b /\len=n)outer).
{ intros b n Seg c len d k [-> ->] D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(raise_row_bound t hp top peer);[|exact(proj1 Size)].
apply(truncate_row_segments s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n Seg)as(Low & Len & High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold segment_apart in *;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(row_segments_below s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qz2603.

Module Qz2604.
Import Parameters.
Import alignment.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz2602 Qz22f8 Qz2603 Qzd4 Qz3 Qz1 Qz158 Qz4a Qz1466 Qzd52 Qz1524 Qz1464 Qzdcb Qz153e Qz18 Qz145e Qz1468 Qz2ac Qz81 Qz54 Qz1562 Qz154a Qz154e Qz11ab Qz11a9 Qze97 Qz5 Qz68b Qz670 Qzc08 Qz64c Qz1522 Qz16c1 Qz1465 Qz153c Qz159 Qzeed Qzebc Qz16c4 Qz16c3 Qz151f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_storage_pointer_keeps_older_region {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")ptr ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_outer_publication,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(named_jset_run s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_journal_linked_table_frame en fin hp log outer key ptr rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart s hp outer b n Row Older)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;reflexivity.
Qed.

Theorem mixed_storage_miss_keeps_older_region {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_write_miss,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer base len Row Seg);unfold contained_word in Cell;lia. }
assert(Q:mixed_query mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros base len c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(mixed_storage_pointer_keeps_older_region mid t next log outer hp key b n
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold contained_word in Cell;lia.
Qed.

Theorem mixed_publish_registered_journal_keys {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:mixed_query en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(mixed_publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
split;[change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)));rewrite Frame;exact Own|].
split;[change(indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact Index|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:retained_inner_layout next outer top r).
{ destruct Form as[(-> & _)|(ns & ord & -> & _)].
- unfold retained_inner_layout;repeat split;intros;auto;lia.
- apply(relocated_inner_layout fin next outer top ns ord (raise_row_bound fin stop top _ Ready(proj1 Order)));lia. }
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.

Theorem mixed_storage_miss_keeps_outer_keys {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
(mixed_query s hp outer addr) ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_keys s log(w2n n)hp outer ->
forall next row fresh,heap_ptr_at t next ->truncate_row t next row ->table_address row=table_address outer ->table_address fresh=hp ->table_bytes fresh=32 ->
retained_journal_keys t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Re:truncate_row en top outer)by(exact(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:retained_journal_keys en log(w2n n)top outer).
{ apply(retained_keys_transport s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(journal_key_region_grow hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:mixed_query en top outer addr).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite(Seg(table_address outer)88);[exact Z|left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(mixed_publish_registered_journal_keys en fin top log outer fresh rows addr n rv Re H ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) J Cap
(journal_before_linked_row s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V) FW
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia) N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:heap_ptr_at fin next)by(change(heap_ptr_at(state_frame fin)next);rewrite <-Exit;exact Nt).
unfold heap_ptr_at in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(ready_instance_unique t next next target row(proj1(truncate_row_frame fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(retained_journal_keys(state_frame t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qz2604.

Module Qz2605.
Import Parameters.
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
Import panProps.
Import Qz1c6 Qz22f8 Qz2110 Qz211d Qz2290 Qz2119 Qzd54 Qz17c Qz1 Qz158 Qz6ad Qzd52 Qz1524 Qz44a Qz1c3e Qz18 Qz81 Qz154e Qz11ae Qze97 Qz5 Qz670 Qzc08 Qz1522 Qz146c Qz1465 Qz1469 Qz159 Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_outer_group {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\root_known_empty t(table_address src) /\
has_word t(strlit "inner")(table_address src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.

destruct Q as[Q|[High End]].
- exact(outer_group s t hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run).
- exact(scratch_outer_group s t hp log target key owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log Run).
Qed.

Theorem mixed_miss_ordered {F}(s t:state 64 F)tx hp log buf r prior addr key ret:
88<=w2n log ->mapped s ->transaction_storage_directory s tx hp log buf r prior ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
mixed_query s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates storage_selection_and_write s log.
Proof.
intros Low M Dir T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached storage_selection_and_write s(update_body writer)x ->
reached storage_write_miss s(update_body writer)x \/ reached value_publication_tail u(update_body writer)x).
{ intros writer x At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as <- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as((Sets & Dels) & Loc).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }

destruct(mixed_outer_group s u hp log r addr P [] M H Base Al Fit J Cap R Query T K G
ltac:(intros q I;inversion I) ltac:(intros c len [-> ->];change journal_bytes with 16777216 in *;lia)
(conj eq_refl eq_refl) Sel)
as(top & row & src & Ptr & _ & Grow & _ & _ & Created & _ & Ready & _ & Name & _).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_ordered u t log top src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) ltac:(rewrite Created;lia) Tail)as(VS & VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End Qz2605.

Module Qz2606.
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
Import Qzc09 Qz2602 Qz22f8 Qz2603 Qzd4 Qz3 Qz1 Qz1471 Qz158 Qz4a Qz1466 Qzd52 Qz1464 Qz184 Qz18 Qz145e Qz1468 Qz2ac Qz81 Qz54 Qzdd3 Qz679 Qz11ab Qz11a9 Qze99 Qze97 Qz5 Qz68b Qz670 Qzc08 Qz64c Qz146b Qz1465 Qz159 Qzeed Qzebc Qz151f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.
Theorem mixed_journal_publish_registered_table {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:mixed_query en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(mixed_publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)) /\indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.

Theorem mixed_registered_publication_frames_peer {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_journal_publish_registered_table en fin hp log outer src prior key rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve W
ltac:(change(owned_terminal_table(state_frame en)(table_address outer)bits(registered_storage_table prior));rewrite Entry;exact Owned)Body)
as(top & row & P & A & Size & Id & R & O & I).
destruct(mixed_journal_linked_table_frame en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & Width & Shape & Sep & Keep).
assert(Eq:target=row)by exact(ready_instance_unique fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,instance_segments src b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(row_segments_below s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n S)as(Low & Len & High).
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold segment_apart in *;lia.
- intros c len d size [-> ->] D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Linked:truncate_row t top src)by exact(raise_row_bound t hp top src(truncate_row_segments s t hp src Peer D B Words)(proj1 Size)).
assert(Z:root_known_empty t(table_address src)).
{ unfold root_known_empty,gas_cell in *;rewrite(Words(table_address src)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp src(table_address src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(truncate_row_frame fin t top row Exit R)_)))).
split;[change(owned_terminal_table(state_frame t)(table_address row)bits(registered_storage_table(src::prior)));rewrite Exit;exact O|].
split;[change(indexed_inner_values(state_frame t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log journal_bytes LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:apart_from(fun d k=>d=c /\k=len)row).
{ apply Sep;[pose proof(row_segments_below s hp src c len Peer Sseg);lia|].
intros d k y size [-> ->] Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold segment_apart in *;lia.
Qed.

Theorem mixed_registered_publication_frames_all {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_registered_publication_frames_peer s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(mixed_journal_linked_table_peers en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Shape & Peers).
assert(Frame:state_frame fin=state_frame t)by exact(eq_sym Exit).
assert(Top:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp).
unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as <-.
assert(Eq:target=row)by exact(ready_instance_unique t top top target row(proj1(truncate_row_frame fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(truncate_row_frame s en hp peer Entry Before)Away Disj)as(Done & Sep).
exact(conj(truncate_row_frame fin t top peer Exit Done)Sep).
Qed.

Theorem mixed_register_storage_miss_peers {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,table_address src=hp /\table_bytes src=32 /\heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments row)src /\
has_word t(strlit "inner")(table_address src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row /\apart_from(instance_segments peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer b n Row Seg);unfold contained_word in Cell;lia. }
assert(Q:mixed_query mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:apart_from(fun b n=>b=log /\n=journal_bytes)src).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid next src Ready Z)as(Src & Empty & _).
assert(Apart:apart_from(instance_segments src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(mixed_registered_publication_frames_all mid t next log outer src prior key
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(owned_terminal_segments s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair & Remain).
destruct(returning_local_call mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold has_word;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:truncate_row mid next peer).
{ apply(raise_row_bound mid hp next peer);[|lia];apply(truncate_row_segments s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp peer b n Before Seg);unfold contained_word in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End & SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(row_segments_below s hp peer b n Before Bs).
pose proof(instance_span mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qz2606.

Module Qz2607.
Import Parameters.
Import alignment.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz1c6 Qz211a Qz2604 Qz22f8 Qz2605 Qz2606 Qz2120 Qz211c Qzd54 Qzd4 Qz17c Qz1 Qz4a Qz1466 Qzd52 Qz1524 Qz1521 Qz1ba Qz1551 Qz1556 Qz184 Qz18 Qz1683 Qzad2 Qz81 Qz154a Qz1535 Qz154e Qz11ab Qz1566 Qze3 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz1522 Qz1523 Qz146c Qz16c8 Qz16c9 Qz16ca Qz1465 Qz16d9 Qz16d7 Qz1469 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_storage_miss_rollback_directory {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->mixed_query s hp outer addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\has_word t(strlit "inner")hp /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & _);pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(journal_before_linked_row s hp log outer Row L)as Away;set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 Row)Away)|intros r q [<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(mixed_register_storage_miss_peers s t hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,contained_word tx 72 x ->memory t x=memory s x).
{ exact(mixed_storage_miss_keeps_older_region s t hp log outer addr P [] tx 72 Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:transaction_storage_directory t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(storage_directory_miss s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(storage_miss_catalog_and_count s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt & Room & Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite <-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+ exact(storage_miss_keeps_rollback_pointers s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+ exact(mixed_storage_miss_keeps_outer_keys s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(storage_miss_extends_inner_history s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.

Theorem mixed_storage_selection_miss_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->mixed_query s hp outer addr ->
has_word s(strlit "key")key ->eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+2) /\
journal_targets t log(w2n n+2)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Rsel:reached storage_selection_and_write s storage_selection s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached storage_selection_and_write s storage_write_miss s).
{ pose proof(branch_run storage_selection_guard storage_write_miss (Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))) s (n2w 1) Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached storage_selection_and_write s q st ->ordered_journal_updates q st log).
{ destruct Updates as(Sets & Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(mixed_storage_miss_rollback_directory s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query (Sub _ _ Rmiss) Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:registered_storage_table srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log outer R L))|intros r q [<-|[]][<-|[]];congruence]. }
destruct(mixed_register_storage_miss_peers s u hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(_ & _ & created & Created & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _ & _ & _ & _ & Loc & _).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:journal_targets u log(w2n n+1)(known_journal_table u tx(table_address row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite <-Next in Actual,Pu,Ku,Iu.
destruct(storage_value_rollback_directory u t tx mid log buf row srcs (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold has_word;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt & Room2 & (stop & out & last & Reg' & More & Id' & D' & P' & K' & I') & Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj (eq_trans Id' Id)(conj D'(conj _ (conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite <-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.

Theorem mixed_sstore_history {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists last sources,FLOOKUP(globals t)journal_key=Some(ValWord last) /\w2n last<=journal_capacity /\
full_journal_directory t tx floor log kb address sources(w2n last) /\
journal_targets t log(w2n last)(known_journal_table t tx address sources) /\pointer_floor lo sources /\
((w2n last=w2n count+1 /\sources=registry) \/
(w2n last=w2n count+2 /\exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\sources=fresh::registry)).
Proof.
intros M Tables (N0 & Grow & Id & Live & Targets & Ptr & Keys & Inner & Low & Cover & Choice)
L After Older Buf Hp Addr K Table Query Run.
subst address.
assert(Inc:forall n:word 64,w2n n<journal_capacity ->w2n(n+n2w 1)%w=w2n n+1).
{ intros n I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in I;lia. }
assert(Weaken:forall rs n,full_journal_directory t tx hp log kb (table_address outer) rs n ->
full_journal_directory t tx floor log kb (table_address outer) rs n).
{ intros rs n (top & row & members & Eq & G & Rest).
exists top,row,members;exact(conj Eq(conj(N.le_trans _ _ _ Grow G)Rest)). }
pose proof Live as(_ & _ & _ & Al & _ & _ & _ & _ & (_ & _ & Each & _) & _).
destruct Choice as[Miss|(src & I & _ & Pair)].
- pose proof Tables as(top & _ & _ & _ & H & _ & _ & _ & Tx & Fst & Msg & Bound & _).
pose proof Live as(_ & _ & _ & _ & H0 & _).
unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(mixed_miss_ordered s t tx hp log kb outer registry target kb ret L M Live Table Addr Q K Miss Run)as Updates.
destruct(mixed_storage_selection_miss_history s t bs tx hp log kb outer registry msg fence first owns count target kb ret
M Tables Live Targets Ptr Keys Inner N0 L ltac:(lia) Older (or_intror After) ltac:(lia) Table Addr Q K Miss Updates Run)
as(fresh & A & Width & C & Cap & Dir & Last).
exists ((count+n2w 1)+n2w 1)%w,(fresh::registry);split;[exact C|].
rewrite !Inc by (try rewrite Inc by lia;lia).
replace (w2n count+1+1)with(w2n count+2)by lia.
refine(conj Cap(conj(Weaken _ _ Dir)(conj Last(conj _ _)))).
+ apply pointer_floor_cons;[exact Low|now rewrite A].
+ right;split;[reflexivity|exists fresh;auto].
- destruct(Each src I)as(Tr & Earlier & Floor & _).
pose proof Live as(_ & _ & _ & _ & Ptr0 & Fit & J & Capacity & _).
pose proof(hit_ordered s t log hp src kb ret M Ptr0 Fit J Capacity Tr Pair K Floor Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count src kb ret M Live I Targets Ptr Keys Inner
N0 L ltac:(lia) (or_intror After) Pair K (earlier_storage_key_query s hp kb src Al Tr Earlier) Updates Run)
as(C & Cap & Dir & Last).
exists (count+n2w 1)%w,registry;split;[exact C|].
rewrite Inc by exact Cap.
refine(conj _(conj(Weaken _ _ Dir)(conj Last(conj Low _))));[lia|left;auto].
Qed.
End Qz2607.

Module Qz2608.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import Qz2117 Qz214d Qz22f8 Qz2603 Qzd4 Qz3 Qz1 Qz158 Qz1674 Qz1664 Qz4a Qzd52 Qzdcb Qz153e Qz1ba Qz18 Qz2ac Qz81 Qz54 Qzed2 Qz154a Qz16e7 Qz11ae Qz11a9 Qz5 Qz670 Qzc08 Qz64c Qz1522 Qz159 Qzeed Qzebc Qz16d2 Qz16c3 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation js:=(function_body guestFn_jset).

Theorem mixed_jset_owners {F}(s t:state 64 F)hp tx log n target key val ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
owner_hist s tx log ->owner_separated s hp tx target ->
evaluate(js,s)=(Some(panSem.Return ret),t) ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros M H Al Fit Low After Before J Cap Count Tr Q T K V Owners Sep Run.
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(journal_before_linked_row s hp log target Tr ltac:(lia))as Away.
pose proof(row_ordered_jset s log hp target M H Fit J Cap Tr T ltac:(lia))as U.
destruct(returning_jset_count s t hp log n _ ret M H Fit Bound J Cap Count T Run)as(Nt & Room).
destruct(typed_jset_writer_frame js s s t hp log target key val ret Tr M H Fit Bound J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & j & At & SetRun & Exit & _ & _ & _ & _ & _ & Span & _ & Names & _).
set(next:=heap_next hp(n2w(table_bytes target)))in *.
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(setter_keeps_frontier (w2n next)en fin _ (path_mapped _ _ _ _ M At)
ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
assert(Ht:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Exit;exact Pt).
destruct(mixed_journal_linked_table_frame s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(_top & _row & _ & _ & _ & _ & _ & _ & _ & Keep).
assert(Tx:apart_from(fun b len=>b=tx /\ len=72)target).
{ pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _).
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
intros b len c k [-> ->] Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia. }
destruct(mixed_journal_linked_table_peers s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(stop & row & Ps & _ & _ & _ & _ & _ & Peers).
unfold heap_ptr_at in Ps;rewrite Ht in Ps;injection Ps as <-.
assert(TxKeep:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Size;unfold gas_cell;rewrite(Keep tx 72);[reflexivity|lia|lia|lia|right;exact After|exact Tx|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact TxKeep].
intros endhp last Hp C off I.
unfold heap_ptr_at in Hp;rewrite Ht in Hp;injection Hp as <-.
rewrite Nt in C;injection C as <-.
destruct(Owners hp n H Count off I)as(peer & Slot & Ready & Gap & Hist).
exists peer;split.
- rewrite TxKeep;[exact Slot|cbn in I;intuition lia].
- split;[exact(proj1(Peers peer Ready Gap(Sep off peer I Slot Ready)))|split;[exact Gap|]].
pose proof(jset_returns_peer_keys js s s t hp log n ret target peer Tr M H Fit ltac:(lia)
J Cap Count T Ready Al Hist Low U M (reached_root _ _) Run)as Keys.
assert(Inc:w2n(n+n2w 1)%w=w2n n+1).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia. }
rewrite Inc;apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top peer peer(N.le_refl _)eq_refl);
[reflexivity|intros k Reg;exact(journal_key_region_grow next peer k top Reg More)|exact Keys].
Qed.
Theorem mixed_owner_jset_prefix {F}(s en fin t:state 64 F)hp top tx log n target key val ret:
heap_ptr_at s hp ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=journal_capacity ->
truncate_row s hp target ->mixed_query s hp target key ->
owner_hist s tx log ->owner_separated s hp tx target ->
mapped en ->heap_ptr_at en top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals en)journal_key=Some(ValWord n) ->
memaddrs en=memaddrs s ->be en=be s ->(forall a,w2n a+8<=w2n hp ->memory en a=memory s a) ->
has_word en(strlit "t")(table_address target) ->has_word en(strlit "key")key ->has_word en(strlit "value")val ->
evaluate(js,en)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros H Low After Before Count Room Tr Q Owners Sep M P A Grow J Cap N D B Old T K V Run Exit.
assert(Row:forall r,truncate_row s hp r ->truncate_row en top r).
{ intros r R;apply(raise_row_bound en hp top r);[apply(truncate_row_segments s en hp r R D B)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia. }
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Tx:forall o,o+8<=72 ->gas_cell en tx o=gas_cell s tx o).
{ intros o Bound;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(O:owner_hist en tx log).
{ apply(owner_hist_keep_c s en tx log hp n top n H Count (N.le_refl _) Owners P (proj1 Grow) N D B).
- intros off r I Slot R b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia.
- exact Tx.
- intros i o Lt Off;unfold gas_cell;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
destruct Off;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(S:owner_separated en top tx target).
{ intros off peer I Slot R.
destruct(Owners hp n H Count off I)as(q & OldSlot & Ready & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
rewrite <-(reusable_address_unique en top top q peer (proj1(Row q Ready))(proj1 R)Eq).
exact(Sep off q I OldSlot Ready). }
assert(Qe:mixed_query en top target key).
{ destruct Q as[Q|High];[left|right;exact High].
destruct Q as[Z|(Alloc & Fit & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(mixed_jset_owners en fin top tx log n target key val ret M P A(proj2 Grow)Low After Before J Cap N(Row target Tr)Qe T K V O S Run)as(Done & Keep).
split.
2:{ intros o Size;change(gas_cell(state_frame t)tx o=gas_cell s tx o);rewrite Exit;exact(eq_trans(Keep o Size)(Tx o Size)). }
intros endhp last Hp C off I.
assert(Pf:heap_ptr_at fin endhp)by(change(heap_ptr_at(state_frame fin)endhp);rewrite <-Exit;exact Hp).
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord last))by(rewrite <-(f_equal (@globals 64 F)Exit:globals t=globals fin);exact C).
destruct(Done endhp last Pf Cf off I)as(r & Slot & R & Gap & Hist).
exists r;split;[change(gas_cell(state_frame t)tx off=Word(table_address r));rewrite Exit;exact Slot|].
split;[exact(truncate_row_frame fin t endhp r Exit R)|].
split;[exact Gap|change(retained_journal_keys(state_frame t)log(w2n last)endhp r);rewrite Exit;exact Hist].
Qed.
End Qz2608.

Module Qz2609.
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
Import Qz1c6 Qz214d Qz22f8 Qz2608 Qz2606 Qz211d Qz2120 Qz211c Qz214f Qzd54 Qz17c Qz1 Qz1669 Qz1664 Qz1665 Qz184e Qz6ad Qzd52 Qz1524 Qz1521 Qz1ba Qz18 Qz64 Qz54 Qzed2 Qz154a Qz16e7 Qz1470 Qz11ae Qze97 Qz5 Qzc08 Qz1522 Qz146c Qz16c1 Qz1465 Qz159 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_miss_owners {F}(s t:state 64 F)tx hp log buf r prior addr key n ret:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address r) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
owner_hist s tx log ->owner_separated s hp tx r ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
mixed_query s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M Dir Low After Before Count Owners Sep T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as(Updates & Loc).
destruct(storage_miss_journal_publication s u tx hp log buf r prior n addr M Dir Count Low T K Updates Sel)
as(en & fin & h & rv & Me & _ & Ev & Exit & He & Ae & Span & Je & Ce & CountE & Room & Tab & Key & Val & _ & Dom & Byte & Old).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
destruct(mixed_owner_jset_prefix s en fin u hp h tx log n r addr hp rv H Low After Before Count ltac:(lia)
R Query Owners Sep Me He Ae ltac:(lia) Je Ce CountE Dom Byte Old Tab Key Val Ev Exit)as(Ou & Tx).
destruct(returning_jset_count en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je Ce CountE Tab Ev)as(Cf & _).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(n+n2w 1)%w)).
{ rewrite(f_equal (@globals 64 F)Exit:globals u=globals fin);exact Cf. }
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }
destruct(mixed_register_storage_miss_peers s u hp log r prior addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & Empty & _ & _ & _ & Name & _ & Peers).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf0).
assert(Su:owner_separated u top tx src).
{ intros off peer I Slot Tr.
destruct(Owners hp n H Count off I)as(q & OldSlot & ReadyQ & Gap & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
destruct(Peers q ReadyQ Gap(Sep off q I OldSlot ReadyQ))as(Qu & _ & Apart).
rewrite <-(reusable_address_unique u top top q peer (proj1 Qu)(proj1 Tr)Eq);exact Apart. }
exact(value_owners u t top tx log (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
Low After ltac:(rewrite Created;lia) ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf0 eq_refl);exact Cap)
Cu Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Ou Su Tail).
Qed.
Theorem mixed_selected_owners {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & _ & _ & _ & Inner & _ & Cover & Choice) Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & _ & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Sep:owner_separated s hp tx outer).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
apply(proj2 Gr outer peer);[apply List.in_or_app;right;exact InO|apply List.in_or_app;right;exact Ip|].
exact(fun E=>Apart off peer Io Cell(eq_sym E)). }
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
exact(mixed_miss_owners s t tx hp log kb outer registry target kb count ret M Live Low After Before Count Owners Sep Table Addr Q K Miss Run).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++(old++fresh)++warm))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
assert(Sep:owner_separated s hp tx r).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
exact(proj2 Gr r peer Iq' (List.in_or_app _ _ _ (or_intror Ip)) (Ne r peer Iq Ip)). }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Ou:owner_hist u tx log).
{ intros p j Hp C off Io;destruct(Owners p j Hp C off Io)as(peer & Cell & R & Gap & Hist).
exists peer;split;[exact Cell|split;[exact(truncate_row_frame s u p peer eq_refl R)|split;[exact Gap|]]].
change(retained_journal_keys(state_frame u)log(w2n j)p peer);exact Hist. }
assert(Su:owner_separated u hp tx r).
{ intros off peer Io Cell R;exact(Sep off peer Io Cell(truncate_row_frame u s hp peer eq_refl R)). }
exact(value_owners u t hp tx log count r kb ret M H Fit Low After (proj1(Inner r I)) J Cap Count
(truncate_row_frame s u hp r eq_refl Tr)
(storage_query_at_frame s u hp r kb eq_refl(earlier_storage_key_query s hp kb r Al Tr Earlier))
T Ku Ou Su Tail).
Qed.
End Qz2609.

Module Qz260a.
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
Import Qzd65 Qz2113 Qz211a Qz22f8 Qz22f9 Qz2121 Qz2120 Qz211c Qz1 Qz156b Qz156e Qz1669 Qz184e Qz4a Qzd52 Qz1521 Qz1ba Qz18 Qzed2 Qze99 Qze97 Qzf0d Qz5 Qzc08 Qz146c Qz16d9 Qz159.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem mixed_selected_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists next,(inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q next ->apart_from X q)) /\
(forall r,List.In r items ->exists q,List.In q next /\table_address q=table_address r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\table_address q=hp).
Proof.
intros RX Away RMt M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(reserved_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (src::items)(row::rest)
X Lay BLog After Pt _ RMt (fun b len a Part=>Keep b len a (or_introl Part)) _ _ _).
+ intros b len U;destruct(Bounds b len(or_intror U));lia.
+ apply(group_sub t stop owns(src::row::(items++rest)));[|exact Gt].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(reserved_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (row::rest) active
X Lay BLog After Pt _ RMt (fun b len a Part=>Keep b len a (or_introl Part)) Gt _ _).
* intros b len U;destruct(Bounds b len(or_intror U));lia.
* intros m Im;exists m;auto.
* intros a m [<-|Ia] Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(remove_spec _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(table_address a=table_address r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply remove_spec;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(hit_ordered s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I))))) Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After) Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite frame_slot_offset in Two by(change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia);lia.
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
Import Parameters.
Import Qz1c13 Qz1f38 Qz2601 Qz2607 Qz22f8 Qz2609 Qz260a Qz1f11 Qz182c Qz211c Qz1f1e Qz8b7 Qz1 Qz184e Qz1466 Qzd52 Qz18 Qzf0d Qzc08 Qz146c.
Open Scope N_scope.


Theorem mixed_sstore_cache_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
G t /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(mixed_selected_cache s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.

Theorem mixed_sstore_reserved_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count X:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_tables_owning t bs tx msg fence first X /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros G builder RX Sep M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(mixed_selected_reservations s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & RT & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qz260b.

Module Qz260c.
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
Import Qz1f0d Qz1c13 Qz25f6 Qz1f38 Qz22f8 Qz260b Qz20f7 Qz182c Qz182f Qz184b Qz214c Qz229d Qz257b Qz2156 Qz211c Qz1c32 Qz1f1e Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz184e Qz1ebf Qzd52 Qz18 Qz185f Qz185e Qz5d5 Qz81 Qz11c8 Qz129a Qzed2 Qzf0d Qz5 Qzc08 Qz1e Qz146c Qz6a5 Qz159 Qzd60 Qz8c5 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem located_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->separated_block_account_key bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t /\ (w2n target<=w2n log \/mixed_query s hp outer target).
Proof.
intros builder G M Gs Rows Selected PL Before After O BA Low Above [Early|Hi] A K T Update.
- split;[|left;lia].
exact(beacon_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above ltac:(lia) A K T Update).
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & _) & _).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(proj1 Lay)as H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
set(active:=(old++fresh)++warm).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(SizeOuter:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
split.
+ refine(query_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above _ A K T Update).
left;rewrite SizeOuter;exact Hi.
+ right;right;rewrite SizeOuter;exact Hi.
Qed.

Theorem set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed y ws bs ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\cache_placed z ws bs /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first /\storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_placed_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(mixed_sstore_cache_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>Query) Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(cache_placed_eq fin z ws bs Frame Pf)|].
split;[exact(cache_frame_eq fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
Theorem set_storage_located_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
runtime_tables_owning y bs tx msg fence first X ->(forall q,List.In q L ->apart_from X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_tables_owning z bs tx msg fence first X /\exists next,R z next /\(forall q,List.In q next ->apart_from X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_reserved_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(mixed_sstore_reserved_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X
(Save X RY) Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>Query) Update Gf We)
as(RF & next & Wf & Apart).
split;[exact(preserve_reservations_frame fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz260c.

Module Qz260d.
Import Qz1ef8.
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
Import Qz2141 Qz1f0d Qz1f0c Qz1c13 Qz1f12 Qz1f38 Qz227b Qz1cfe Qz1f11 Qz20f7 Qz182c Qz20f6 Qz22ec Qz24a5 Qz25f9 Qz184b Qz1f15 Qz1f31 Qz2289 Qz212f Qz2144 Qz2130 Qz2133 Qz1c32 Qz1f1e Qz1f1b Qz1f3a Qz1860 Qz215f Qz8b7 Qzd4 Qz3 Qzf18 Qz3e4 Qz1531 Qz44f Qz184e Qzde Qz11ff Qz1ebf Qzd52 Qz1b3d Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz129a Qzed2 Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).


Lemma located_readable_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_indexes s bs tx ->separated_block_account_key bs target ->readable_block s bs target.
Proof.
intros R Reads Pos.
pose proof R as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target s bs target hp H Al (located_index_key s bs pl rows n bo arr tx log builder msg fence first target R (proj2 Reads) Pos))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique s h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
Qed.

Theorem located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
separated_block_account_key bs target ->remaining_links h tx ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\
cache_placed x0 ws bs /\exists next,
cache_prefix x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj (read_indexes_state_frame x y bs tx Eq Ix)
(conj (cache_placed_eq x y ws bs Eq Px) (ex_intro _ row(conj
(cache_frame_eq x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx) Sx)))))).
- intros x y Mx Op (Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z ->Inv z)
by(intros ((A & B) & F) Cz;exact(conj A(conj B(conj (F Ix) Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep (conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ pose proof(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx) Ix Position)as Kx.
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
Qed.
End Qz260d.

Module Qz260e.
Import Qz1ef8.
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
Import Qz2145 Qz1d09 Qz1f0d Qz1c13 Qz1f12 Qz1f38 Qz260c Qz227b Qz260d Qz1cfe Qz20f7 Qz182c Qz22ec Qz24a5 Qz256c Qz182f Qz184b Qz257e Qz1f15 Qz1f31 Qz212c Qz2289 Qz212d Qz212f Qz2144 Qz2130 Qz228a Qz2133 Qz215b Qz1c32 Qz1f1e Qz1f1b Qz2560 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qzf18 Qz3e4 Qz1531 Qz44f Qz184e Qzde Qz11ff Qz1ebf Qzd52 Qz473 Qz1b3d Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qz54 Qze3 Qz1828 Qzf0d Qz5 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem located_reserved_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
separated_block_account_key bs target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
runtime_tables_owning h bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
G t /\runtime_tables_owning t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>runtime_tables_owning u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->apart_from X q)).
refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(conj RH(ex_intro _ items(conj Rh Away0)))) Run Good Time).
- intros x y Mx Op (Gx & RX & L & Rx & Ax).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx) Ax)].
destruct Op as(Gl & Dm & B & W).
refine(runtime_tables_heap_frame x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & RX & L & Rx & Ax) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->preserves_reservations x z bs tx msg fence first ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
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
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(proj2(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
apply Keep.
2:{ exact(proj2(saved_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix)). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(set_storage_located_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg
(preserve_reservations_frame x y bs tx msg fence first eq_refl X RX) Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz260e.

Module Qz260f.
Import Qz1ef8 Qze2e.
Import Qz8e9 Qz927.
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
Import Qz2145 Qz1f0d Qz1c13 Qz21de Qz1f38 Qz228b Qz260e Qz227b Qz260d Qz228c Qz1bf4 Qz1f11 Qz20f7 Qz2109 Qz2278 Qz182c Qz182f Qz184b Qz1f0e Qz2291 Qz229d Qz1f31 Qz212c Qz2123 Qz212d Qz2273 Qz228a Qz2133 Qz215b Qz211c Qz2134 Qz1f21 Qz22a0 Qz22a1 Qz1c32 Qz1f1e Qz1c10 Qz1f3a Qz210a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz1899 Qz1388 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz1aac Qz11ff Qz1ebf Qzd52 Qz138f Qzf21 Qz18 Qz185f Qz185e Qz1c51 Qz1c4f Qz2ac Qz5d5 Qze93 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qze3 Qz138e Qzf0d Qz5 Qzc08 Qz1010 Qzdde Qz1e Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
separated_block_account_key bs target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
startup_stack t ev rec /\runtime_tables_owning t bs tx msg fence first X /\
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q items ->apart_from X q)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(located_readable_key h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (read_indexes_state_frame s h bs tx Eq Reads) Position)as QueryH.
destruct(located_reserved_exit input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell QueryH Ch Sep Position (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End
(preserve_reservations_frame s h bs tx msg fence first Eq X RX) Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(owning_heap_frame y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz260f.

Module Qz2610.
Import Qz1ef8.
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
Import Qz2145 Qz1f0d Qz1f0c Qz1c13 Qz1f12 Qz1f38 Qz260c Qz227b Qz260d Qz1cfe Qz1f11 Qz20f7 Qz182c Qz20f6 Qz22ec Qz24a5 Qz25f9 Qz184b Qz1f15 Qz1f31 Qz212c Qz2289 Qz212d Qz212f Qz2144 Qz2130 Qz228a Qz2133 Qz215b Qz1c32 Qz1f1e Qz1f1b Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qzf18 Qz3e4 Qz1531 Qz44f Qz184e Qzde Qz11ff Qz1ebf Qzd52 Qz473 Qz1b3d Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qz54 Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem located_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
separated_block_account_key bs target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\exists L,R t L /\cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (u:state 64 HostMemory) L=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Good Time).
- intros x y Mx Op (Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & L & Rx & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z items ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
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
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
pose proof(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx) Ix Position)as Kx.
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz2610.

Module Qz2611.
Import Qz1ef8 Qze2e.
Import Qz8e9 Qz927.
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
Import Qz2145 Qz1ef9 Qz1f0d Qz1f0c Qz1c13 Qz21de Qz1f38 Qz228b Qz2610 Qz227b Qz260d Qz228c Qz1bf4 Qz1f11 Qz20f7 Qz2109 Qz2278 Qz182c Qz20f6 Qz184b Qz1f0e Qz2291 Qz229d Qz1f31 Qz212c Qz2123 Qz212d Qz2273 Qz228a Qz2133 Qz215b Qz211c Qz2134 Qz1f21 Qz22a0 Qz22a1 Qz1c32 Qz1f1e Qz1c10 Qz1f3a Qz210a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz1899 Qz1388 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz1aac Qz11ff Qz1ebf Qzd52 Qz138f Qzf21 Qz18 Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qze93 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qze3 Qz138e Qz5 Qz1010 Qzdde Qz1e Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
separated_block_account_key bs target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
G t /\startup_stack t ev rec /\exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W (Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & (Gt & Qt)) & St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(located_readable_key h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (read_indexes_state_frame s h bs tx Eq Reads) Position)as QueryH.
destruct(located_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell QueryH Ch Sep Position (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz2611.

Module Qz2612.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz2486 Qz2600 Qz260f Qz2611 Qz22a2 Qz227b Qz1f4b Qz2233 Qz21ad Qz235a Qz1bf4 Qz2084 Qz2228 Qz21c2 Qz182c Qz2515 Qz25ff Qz1f50 Qz2273 Qz1f1e Qz1f39 Qz1f3a Qz8b7 Qz1b08 Qz3 Qz138d Qz189f Qz44f Qz1684 Qz200f Qz1f4a Qzd7b Qz1a9 Qz4a Qz1376 Qz8b1 Qzd52 Qz133e Qz18 Qz1374 Qz136c Qz5d5 Qz81 Qz129a Qz1981 Qz5 Qz1e Qz8f2 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem located_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->target_location s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(active_cell_shape_hp s ev rec hp _ (full_pair s ev rec Full) Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(allocated_packet_ranges s bs tx msg fence first ev rec tail hp Hp C (Res ev E) _ _ Old))|].
exists(packet_allocations s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae);destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.

Theorem readable_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(located_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.

- refine(created_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.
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
Import Ast.
Import Qzd4 Qz3 Qz1 Qz1273 Qz1272 Qz1271 Qz18 Qz1377 Qz5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.

(* With no growth the three array pointers and the capacity agree.
   At a crossing the keys start at the incoming heap cursor. *)
Theorem deletion_array_origin {F}(s t:state 64 F)(tab okeys onodes oord b ev cursor:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at s cursor ->gas_cell s ev 136=Word tab ->gas_cell t ev 136=Word tab ->
forall base len,relocated_segment t ev base len ->relocated_segment s ev base len \/w2n cursor<=w2n base.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros Ptr Pub Out base len (d & k & n & o & c & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Out in Sl;injection Sl as <-.
assert(Back:forall pos' next' root' tag',
linked_post t tab keys nodes ord pos' next' root' size stride cap(fun i=>0<w2n i<w2n next')tag' ->
relocated_segment s ev k len).
{ intros pos' next' root' tag' (_ & Head' & Lay' & _).
destruct Post as(_ & Head & Lay & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & Nt & _ & Ot).
exists tab,k,n,o,c;refine(conj Pub(conj _(conj _(conj _(conj _(conj Bound(conj Low(conj eq_refl End)))))))).
- rewrite(proj2 Ks),<-(proj2 Kt);exact K0.
- rewrite(proj2 Ns),<-(proj2 Nt);exact N0.
- rewrite(proj2 Os),<-(proj2 Ot);exact O0.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),<-(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));exact C0. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
left;exact(Back pos' next' root' tag' Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ left;exact(Back pos next root tag Same).
+ right;destruct Post' as(_ & _ & Lay' & _).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & _).
rewrite(proj2 Kt)in K0;injection K0 as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Hpg;injection Hpg as <-;lia.
Qed.
End Qz2613.

Module Qz2614.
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
Import Qz220a Qz2613 Qz224d Qz2212 Qz2207 Qz1279 Qz101e Qz2f2 Qzd4 Qz3 Qz1369 Qz6c0 Qz1273 Qz3e4 Qz1386 Qz4a Qzde Qz1376 Qz8b1 Qz1b3d Qz18 Qz649 Qz2ac Qz3d2 Qz31e Qz81 Qz1377 Qz5 Qz6ba Qz1010 Qz149 Qzd3 Qz159 Qz173 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem deletion_call_headers {F}(s h x t:state 64 F) ev rec tx msg hp site args body ls rt ret:
mapped h ->active_child h ev ->frame_record ev ->heap_ptr_at s hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
log_header_frame x t ev /\
(forall base len,relocated_segment t ev base len ->relocated_segment s ev base len \/w2n hp<=w2n base).
Proof.
intros M Ev Fr H (tab & ok & on & oo & oc & size & stride & Pub & R & Order &
(l & data & n & cap & L & Vec & Low & Gap & _) & BoundRec & Above & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101e.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(Sy hp H)as(z & Z & Le & Cover).
pose proof(heap_fold y cursor z Py Z)as Id;subst z.
assert(Ry:deletion_ready y tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s y tab ok on oo oc size stride R Dom).
- intros low(q & Q & Bound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists cursor;exact(conj Py(conj(N.le_trans _ _ _ Bound Le)Max)).
- intros p B;exact(Keep tab Pub p (or_intror(or_intror B))). }
specialize(Above l L).
assert(High:forall p,w2n tab+88<=w2n p ->memory t p=memory x p).
{ intros p Roof.
apply(deletion_step_keep y t tab ok on oo key p oc size stride (Word val) ret Ry My T K V Run).
- change(w2n heap_limit)with scratchStart;unfold scratch_table_order in Order;lia.
- unfold table_apart,seg_apart,scratch_table_order in *;lia. }
assert(Record:forall i,i<=136 ->gas_cell t ev i=gas_cell x ev i).
{ intros i Small;unfold gas_cell;apply High.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[apply Record;lia|].
intros q S i I;unfold gas_cell in S;rewrite(Keep tab Pub _ (or_introl eq_refl))in S.
unfold gas_cell in L;rewrite L in S;injection S as <-.
unfold gas_cell;apply High;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;lia);lia.
- intros base len Seg.
destruct(deletion_array_origin y t tab ok on oo key ev cursor oc size stride (Word val) ret
Ry My T K V Run Py Slot (eq_trans(Record 136 ltac:(lia)) Slot) base len Seg)as[Prev|Fresh];[left|right;lia].
destruct Prev as(d & keys & nodes & ord & c & S & K0 & N0 & O0 & C0 & Rest).
change(gas_cell x ev 136=Word d)in S;rewrite Slot in S;injection S as <-.
assert(Header:forall i,i<88 ->gas_cell y tab i=gas_cell s tab i).
{ intros i Small;unfold gas_cell;apply(Keep tab Pub);right;right;left.
pose proof(w2n_lt ev);rewrite frame_slot_offset by lia;lia. }
exists tab,keys,nodes,ord,c;rewrite <- !Header by lia;auto 8.
Qed.
End Qz2614.

Module Qz2615.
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
Import Qz220a Qz1279 Qz2f2 Qzd4 Qz3 Qz1 Qz135f Qz1362 Qz6c0 Qz1273 Qz1386 Qz4a Qz18 Qz1377 Qz5 Qz6ba Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A setter can modify the scratch header and its old arrays, or
   allocate fresh arrays. This footprint is independent of the client
   protecting an older word. *)
Lemma deletion_old_clear {F}(s:state 64 F) ev hp tab ok on oo oc size stride a:
heap_ptr_at s hp ->gas_cell s ev 136=Word tab ->
scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
w2n a+8<=scratchStart ->
(forall base len,relocated_segment s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
deletion_arrays_clear s tab stride a.
Proof.
intros Ptr Pub (Lo & ON & NK & KT & _) R Low Clear keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold seg_apart;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(heap_fold s hp top Ptr Pt)as Id;subst top.
assert(Seg:relocated_segment s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _ (conj eq_refl _))))))));lia. }
specialize(Clear _ _ Seg).
unfold seg_apart;repeat split;lia.
Qed.

Theorem deletion_protected_word {F}(s x t:state 64 F)ev tx msg hp a tab ok on oo oc size stride key value ret:
heap_ptr_at s hp ->
gas_cell s ev 136=Word tab ->scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,bounded_deletion_cell s tab a ->memory x a=memory s a) ->
mapped x ->heap_in_range x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
(exists h,heap_ptr_at x h /\w2n a+8<=w2n h) ->
(forall base len,relocated_segment s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a.
Proof.
intros H Pub Order R Step Dom Keep M (h & P & Lo & Max & A) T K V Run (h' & P' & Bound) Clear.
pose proof(heap_fold x h h' P P')as Eq0;subst h'.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold x h z P Z)as Id;subst z.
assert(Rx:deletion_ready x tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & PriorBound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ PriorBound Le)Max)). }
apply(deletion_step_low x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->gas_cell x tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite frame_slot_offset by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(deletion_old_clear s ev hp tab ok on oo oc size stride a H Pub Order R
(N.le_trans _ _ _ Bound Max) Clear keys nodes ord cap A1 A2 A3 A4 Small).
Qed.
End Qz2615.

Module Qz2616.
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
Import Qz21bc Qz1c13 Qz21bf Qz1f38 Qz1f4b Qz2233 Qz21ab Qz21ad Qz2084 Qz2228 Qz2234 Qz222a Qz1f50 Qz1f1e Qz1f39 Qz8b7 Qz3c9 Qz189f Qz184e Qz200f Qz1f4a Qz4a Qz8b1 Qz1b44 Qzd52 Qz1aff Qz1374 Qz2c Qz136c Qz1981 Qzf0d Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


(* Only the rows shared by the packet and the cache witnesses must
   survive. Neither witness needs to extend the other. *)
Definition packet_layout_step kb:Prop:=
forall ws item L,cache_placed s ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma common_packet_step start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_tail_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall a,copy_clear ev rec a ->(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
copy_watch s pre bs tx msg fence first ev rec a) ->
packet_layout_step kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((Res & Pack) & Clear & Capacity) Tail Watch Step.
pose proof(proj1(proj1 X))as(E & R & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x /\active_child t ev /\
(forall L,floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,cache_prefix pre w q k bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(_ & Hand & _).
exact(Tail rec x Fr Gap Cls Away Hand (Watch x Cls Away Hand Cell)). }
assert(Header:owned_packet_cell s ev (ev+n2w 88)%w).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer & _ & Et & Row & CacheEnd).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj1(proj2(Keep x A H))))as Stable.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(SubGap:storage_cache_gap bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
destruct(Step ws item L Placed SubGap Common Prefix)as(Preserved & Cached).
pose proof(CacheEnd ws item kb Cached)as Ct.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full (fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
+ exact(Row L Preserved).
+ intros r I b len c z Alloc Seg;exact(Apart r (proj2(Sub r I)) b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Prefix.
End Qz2616.

Module Qz2617.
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
Import Qz1c13 Qz1f38 Qz21ad Qz1f50 Qz1f1e Qz1f39 Qz8b7 Qz184e Qz200f Qz1f4a Qz8b1 Qz2c Qz5 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

(* The row registry allows extra tables. Restrict its transport to
   rows disjoint from the initial log vector and deletion arrays. *)
Definition destruct_gap {F}(s:state 64 F) bs pl bo tx log msg fence L item:Prop:=
storage_cache_gap bs pl bo tx log msg fence L item /\
forall ev,active_child s ev ->forall r,List.In r L ->apart_from(packet_allocations s ev)r.

Section Prefix.
Context {F:Type}(s pre:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition destruct_layout_step kb:Prop:=
forall ws item L,cache_placed s ws bs ->
destruct_gap s bs pl bo tx log msg fence L item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma destruct_common_rows start ev kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->
exists ws item L,cache_placed s ws bs /\destruct_gap s bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((_ & Pack) & Clear & _) E.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(SubGap:storage_cache_gap bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
exists ws,item,L;refine(conj Placed(conj (conj SubGap _) (conj Common Prefix))).
intros parent A r I.
assert(parent=ev)by(unfold active_child in A,E;rewrite E in A;now injection A).
subst parent;exact(Apart r (proj2(Sub r I))).
Qed.
End Prefix.
End Qz2617.

Module Qz2618.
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
Import Qz1ef9 Qz1f0c Qz2616 Qz2212 Qz1cfe Qz1f0e Qz1c32 Qz8b7 Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3c8 Qz3e4 Qz1a9 Qz2c2 Qzde Qz8b1 Qzd52 Qz473 Qz18 Qz2c Qz2ac Qz10 Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz1576 Qz165f Qz5 Qz1c5c Qz1c5d Qz1010 Qzc Qz159.
Import Qz2617.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma layout_move (x y:state 64 F):operand_heap x y ->Step x ->Step y.
Proof.
intros (G & D & B & W) Old ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
split.
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+ intros;now rewrite G.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
Qed.

Lemma layout_same (x y:state 64 F):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq;apply layout_move;apply(operand_heap_frame x x y Eq);repeat split;intros;reflexivity.
Qed.

Definition destruct_sites main (start:state 64 F) lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.

Theorem destruct_layout main (start t:state 64 F) lower ev rec:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->destruct_sites main start lower ->
evaluate(frame_dispatch_call,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_flow h y ev Step r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _;exact(layout_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- apply(layout_same s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
set(Q:=fun y:state 64 F=>Step y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(layout_same x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code s);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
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
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(layout_same z (set_locals(locals s)z) eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(layout_same last t Fin).
intros ws item L Placed Sep Seed Prefix.
destruct(layout_same z entry eq_refl Qz ws item L Placed Sep Seed Prefix)as(Rows & Cache).
split.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last exception_fn _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros;apply Words;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
* intros key I;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros;apply Words;lia.
Qed.
End Layout.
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
Import Qz1c5b Qz4f5 Qz1cfc Qz2616 Qz2618 Qz221f Qz21ab Qz237a Qz2126 Qz1f39 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz4a Qz23 Qzd52 Qz12bc Qz18 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qze3 Qz5 Qz1010 Qz1e Qz4f.
Import Qz2617.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem alive_layout input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y).
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Layout as(w & row & _ & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
split.
- exact(optional_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows).
- exact(optional_paid_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Work Sponge target Kp Kb eq_refl Cache). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(layout_move o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem destruct_alive_layout input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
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
exact(alive_layout input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Run).
Qed.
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
Import Qz1c5b Qz1cfc Qz1f0b Qz229a Qz2616 Qz2618 Qz24c9 Qz2180 Qz21ab Qz2244 Qz22eb Qz182f Qz25ee Qz25ef Qz1f39 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1010 Qz1e.
Import Qz2617.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_getter_layout input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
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
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
destruct Layout as(w & row & _ & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode)as(Kp & Kb).
split.
+ exact(get_account_rows input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound Sponge Before After key Kp Kb A Rows).
+ exact(get_account_cache input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I)))as(Tx & Bl).
split.
+ exact(resident_getter_rows input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+ exact(resident_getter_cache input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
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
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz1cfc Qz218d Qz2616 Qz2618 Qz221f Qz2188 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzd52 Qz18 Qz1374 Qz2ac Qz31e Qz81 Qz1cfb Qz5 Qzc08 Qz1010 Qz4f.
Import Qz2617.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_layout (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z.
Proof.
intros M B At Here En Run Old.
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
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rs & Cs).
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) Before After Rs).
- exact(warm_address_prefix y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End Qz261b.

Module Qz261c.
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
Import Qzd65 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz22f8 Qz2603 Qz25d0 Qz1572 Qz2121 Qz1f1e Qzd4 Qz3 Qz17c Qz1 Qz156b Qz1667 Qz1384 Qz156e Qz1665 Qz184e Qz4a Qzd52 Qz184 Qz1321 Qz18 Qzdf2 Qz2ac Qz81 Qzed2 Qz17e4 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz1e Qz6a5 Qz159 Qzebc Qz4f.
Import Qz156a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.

(* A relocated cache can lie between the journal and the fence. Only the
   journal bytes and the registered inner tables need static separation. *)
Definition journal_cache_gap (log:word 64) L item:=
apart_from(fun b len=>(b=log /\len=journal_bytes) \/
exists r,List.In r L /\instance_segments r b len)item.

Lemma journal_cache_of_storage bs pl bo tx log msg fence L item:
storage_cache_gap bs pl bo tx log msg fence L item ->journal_cache_gap log L item.
Proof.
intros Gap b len c k [J|I];apply(Gap b len c k);[do 3 right;left;exact J|do 7 right;exact I].
Qed.

Lemma storage_cache_gap_at_runtime {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ws item kb:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ->
forall r,List.In r((o2++f2)++w2) ->forall b len c k,instance_segments r b len ->
instance_segments item c k ->segment_apart b len c k.
Proof.
intros (_ & _ & _ & hp & old & fresh & warm & Lay & Sep) Lay2 r I b len c k Sg Seg.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(rows_unique s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(rows_unique s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(rows_unique s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len (or_intror Seg) Sg)as Away.
unfold segment_apart in *;tauto.
Qed.

(* The placement at the driver head gives the two numeric bounds on ws.
   Requiring the entire witness forest at each nested call is unnecessary. *)
Lemma slot_write_group {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb:
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->w2n ws+40<=w2n bs ->journal_cache_gap log items item ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first items ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp owns(items++(old++fresh)++warm) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Proof.
intros owns C Low Span Gap Ext Lay.
destruct(Ext hp old fresh warm Lay)as((Items & Pair) & _).

split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k [Orig|[(-> & ->)|S]] Seg.
+ exact(A b len c k Orig Seg).
+ assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(A _ _ _ _ Early Seg);unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in A;lia.
+ assert(Away:segment_apart c k b len).
{ apply List.in_app_or in I as[Inner|Rest].
- apply(Gap c k b len);[right;exists q;auto|exact S].
- apply(storage_cache_gap_at_runtime s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item kb C Lay q Rest c k b len Seg S). }
unfold segment_apart in *;tauto.
- pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj1 C)as(h & P & _ & _ & Base & Ready).
unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
intros b len [I|I];[exact(Bounds b len I)|exact(cache_regions_fit s h ws item Base Ready b len I)].
Qed.
Theorem slot_after_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated ws item kb prior:
let full:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->w2n ws+40<=w2n bs ->journal_cache_gap log prior item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
w2n hp<=w2n top ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->heap_ptr_at t top ->
(forall b len a,full b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
reusable_instance_group t top full(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\table_address q=table_address m) ->
(forall r m,List.In r next ->List.In m items ->table_address r<>table_address m) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros full owns items Lay Cache Low Span Gap (h & os & fs & warm2 & Post) Ws D B Grow Before After Pt Hold Group Cover Ne.
assert(Keep:forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a)by(intros b len a I;exact(Hold b len a (or_introl I))).
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr & _).
unfold heap_ptr_at in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
gas_cell t(owner_record o bs tx msg)(record_offset spec)=gas_cell s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(owner_offset_fits o spec I)as Fit.
pose proof(w2n_lt hp);unfold gas_cell;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(From:forall q,List.In q((os++fs)++warm2) ->exists m,List.In m items /\table_address q=table_address m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(bound_row_address_origin s t bs _ _ _ Bl Bo (Cells block_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(bound_row_address_origin s t tx _ _ _ Tl To (Cells transaction_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(bound_row_address_origin s t msg _ _ _ Wl Wo (Cells warm_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
destruct Cache as((h & H & A & Cap & Base & Ready) & Key & Buf & _).
pose proof(proj1 Lay)as P.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
split.
- exists top;split;[exact Pt|].
pose proof Post as(_ & Al & Max & _).
refine(conj Al(conj Max(conj Base _))).
refine(cache_regions_frame s t hp top ws item Ready Grow Ws D B _).
intros b len a Reg Cell;apply(Hold b len a (or_intror Reg));[|exact Cell].
destruct Reg as[(-> & ->)|Seg];[left;lia|].
pose proof(Gap log journal_bytes b len ltac:(tauto) Seg);unfold segment_apart in *;tauto.
- split;[exact Key|split;[exact Buf|]].
exists top,os,fs,warm2;split;[exact Post|].
intros q I b len c k Reg Seg.
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
pose proof(reusable_address_unique t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)))as ->.
exact(proj2(proj1 Group r Ir') b len c k (or_intror Reg) Seg).
Qed.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem mixed_jset_group {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(js,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:apart_from(fun b n=>b=log /\n=journal_bytes)target).
{ intros b n c k [-> ->] D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_ & _ & End).
destruct(mixed_journal_linked_table_frame s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap Away Q M T K V Run)
as(top & row & P & A & Grow & Id & Width & Done & Apart & Keep).
assert(Each:forall q b len,List.In q peers ->instance_segments q b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\segment_apart b len log journal_bytes /\
apart_from(fun c k=>c=b /\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base & W & Wide & Rep) & Gap).
split;[exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold segment_apart in *;tauto|].
intros x n c k [-> ->] D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L & N & E) & Gap & S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply group_cons.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(runtime_group_data_frame s t hp top owns peers
(group_sub s hp owns (target::peers) peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+ exact(proj1 Done).
+ intros b n c k O D.
refine(Apart b n (proj2(proj2(Bounds _ _ O))) _ b n c k (conj eq_refl eq_refl) D).
intros x m d l [-> ->] S;exact(Safe _ _ _ _ O S).
+ intros q I _.
assert(Gap:apart_from(instance_segments q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_ & _ & E) & _ & S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L & N & E).
refine(Keep b len a L N E Gap _ W);intros x m c k [-> ->] S;exact(Safe _ _ _ _ O S).
Qed.

Theorem owner_jset_cache_slot {F}(start s t:state 64 F) off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
List.In off [16;48;64] ->leaf_table_slot s tx off tab ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
journal_cache_gap log L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "value")value ->reached Qz1e.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
(forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
mixed_query s hp r key) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K Ioff Slot (prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _) Base Span Cache Gap RM V At Run Q.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
destruct(O hp rn H N off Ioff)as(r & Sr & Tr & _).
assert(Ar:table_address r=tab)by(rewrite(proj2 Slot)in Sr;injection Sr;auto).
subst tab.
destruct(slot_write_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
set(active:=(old++fresh)++warm)in *.
set(rest:=remove_address r active).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:reusable_instance_group s hp owns(r::(L++rest))).
{ apply(group_sub s hp owns(L++active));[|exact Gr].
intros q [<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(remove_spec _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->table_address r<>table_address q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))]. }
assert(Post:forall top row,heap_ptr_at t top ->w2n hp<=w2n top ->table_address row=table_address r ->
reusable_instance_group t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\table_address q=table_address m).
{ intros m I;destruct(classic(table_address m=table_address r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply remove_spec;auto|reflexivity]. }
assert(G:reusable_instance_group t top owns(L++row::rest)).
{ apply(group_sub t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(slot_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L (row::rest) ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
pose proof(Q hp r H eq_refl Tr)as Query.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(mixed_jset_group s t hp log r key value ret owns (L++rest) Ms H Fit J Cap Tr Query T K V Group Diff Bounds Log Run)
as(top & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top row Pt (proj1 Grow) Id Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jset,s)(proj1 Ms) eq_refl _ _ Run) Dom Byte).
Qed.

Theorem query_jset_cache_rows {F}(start s t:state 64 F) off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
let Rows:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:state 64 F=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.In off [16;48;64] ->leaf_table_slot s tx off tab ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
journal_cache_gap log L item ->
reached Qz1e.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n log+journal_bytes<=w2n tab ->
(forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->read_query hp r key) ->
Rows t /\Cache t /\
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After T K V Off Slot R Base Span C Gap Site Run Floor Q.
destruct(query_jset_rows start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia) Low Before After Site Run T K V Off Slot R Floor Q)as(Rt & Keep).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(conj Rt(conj _ Keep)).
refine(owner_jset_cache_slot start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K Off Slot R Base Span C Gap RM V Site Run _).
intros hp r H A Tr;destruct(Q hp r H A Tr)as[High|Res];[now right|left;now right].
Qed.
End Qz261c.

Module Qz261d.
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
Import Qzd65 Qz1c13 Qz229a Qz261c Qz22eb Qz1f1e Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qz1386 Qz184e Qzd52 Qz18 Qz2ac Qz81 Qzed2 Qzf13 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz6a5 Qz129f Qzd60 Qz8c5.
Import Qz1ebf Qz233a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.

Lemma readable_reserved bs tx msg fence first (s:S) key:
readable_key bs tx msg fence first s key ->
separated_block_account_key bs key \/reserved_address_key s bs tx msg fence first key.
Proof. intros [K|(Al & _ & O)];[now left|right;exact(conj Al O)]. Qed.

Theorem account_journal_preserves_local_reserved (start en s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start commit en ->has_word en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->(separated_block_account_key bs key \/reserved_address_key s bs tx msg fence first key) ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
journal_cache_gap log L item ->
Rows t /\Cache t /\
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
pose proof R as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & Al & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & Gr & _).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(commit_jset_operands en s tx Code Site Ts)as(tab & arg & value & Dom & Slot & T & K & V).
pose proof(modify_state_commit_journal_key en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
refine(query_jset_cache_rows start s t 16 tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K V (or_introl eq_refl) (conj Dom Slot) R Base Span C Gap (reached_trans _ _ _ _ _ _ At Site) Run ltac:(lia) _).
intros top r P Id Tr.
pose proof(heap_fold s hp top H P)as Eq;subst top.
subst tab.
destruct Read as[Sep|Created].
2:{ right;exact(reserved_address_key_row s bs tx msg fence first key spec hp r Created Member eq_refl Slot H (proj1 Tr)). }
destruct(row_binding_member s tx tx_rows fresh spec Bind Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(reusable_address_unique s hp hp r actual (proj1 Tr)(proj1(proj1 Gr actual I)));
pose proof(proj2 Field)as B;change(gas_cell s tx 16=Word(table_address actual))in B;rewrite Slot in B;now injection B).
subst actual;change(table_bytes r=20)in Bytes.
destruct Sep as[Small|High].
- right;pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(SmallKey:w2n key+table_bytes r+7<=w2n(table_address r))by lia.
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Layout End Al (or_introl SmallKey))).
- left;rewrite Bytes;exact High.
Qed.

Theorem account_journal_preserves (start en s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start commit en ->has_word en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->readable_key bs tx msg fence first s key ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
storage_cache_gap bs pl bo tx log msg fence L item ->
Rows t /\Cache t /\
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
exact(account_journal_preserves_local_reserved start en s t ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key
M Before Low After At Addr Site Run Fields (readable_reserved _ _ _ _ _ _ _ Read) R Base Span C (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.
End Qz261d.

Module Qz261e.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze99 Qze97 Qz5 Qz670 Qzc08 Qz159 Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Definition runtime_cells {F}(s t:state 64 F)bs tx msg hp owns:=
(forall addr,contained_word bs 80 addr \/contained_word tx 72 addr \/contained_word msg 176 addr ->memory t addr=memory s addr) /\
forall old fresh warm,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall r b n addr,List.In r ((old++fresh)++warm) ->instance_segments r b n ->
contained_word b n addr ->memory t addr=memory s addr.

Lemma runtime_cells_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->runtime_cells s t bs tx msg hp (message_table_regions bs pl rows n bo arr tx log builder fence first) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte (Keep & Group).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;left;split;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;right;left;split;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;right;right;split;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
exact(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte (Group old fresh warm Block Tx Warm Gr)).
Qed.
End Qz261e.

Module Qz261f.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze99 Qze97 Qz5 Qz670 Qzc08 Qz159 Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import Qz6a5 Qz261e Qzef6 Qzf0c Qzed2 Qz6f5 Qzde Qz4a Qzd4.
Import List.
Import ListNotations.

Import Qze98 Qzddd Qz184 Qz1828.
Definition stable_warm {F}(s t:state 64 F)msg:=
memaddrs t=memaddrs s /\be t=be s /\
(forall i,i=152 \/i=160 ->gas_cell t msg i=gas_cell s msg i) /\
forall hp,heap_ptr_at s hp ->exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop /\
forall ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->
(forall r,List.In r ws ->reusable_instance_ready s hp r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.

Lemma stable_warm_trans {F}(s t u:state 64 F)msg:
stable_warm s t msg ->stable_warm t u msg ->stable_warm s u msg.
Proof.
intros(D & B & H & A)(E & C & J & W).
refine(conj(eq_trans E D)(conj(eq_trans C B)(conj (fun i I=>eq_trans(J i I)(H i I)) _))).
intros hp P;destruct(A hp P)as(top & Pt & Le & Keep);destruct(W top Pt)as(stop & Ps & Le' & Last).
exists stop;split;[exact Ps|split;[lia|]].
intros ws Rows Live.
specialize(Keep ws Rows Live).
assert(Rows':List.Forall2(represents_block_row t msg)message_access_rows ws).
{ inversion Rows as[|? a ? ? Ha Tail];subst;inversion Tail as[|? b ? ? Hb End];subst;inversion End;subst.
constructor;[|constructor;[|constructor]];unfold represents_block_row,leaf_table_slot in *;
rewrite D,H by (cbn;auto);assumption. }
assert(Ready:forall r,List.In r ws ->reusable_instance_ready t top r).
{ intros r I;destruct(Live r I)as(Base & Width & Wide & Rep).
refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Rep Le Width eq_refl D B (Keep r I)). }
intros r I b len a Seg Cell;exact(eq_trans(Last ws Rows' Ready r I b len a Seg Cell)(Keep r I b len a Seg Cell)).
Qed.

Lemma stable_warm_data {F}(s t:state 64 F)msg:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->stable_warm s t msg.
Proof.
intros E G D B;refine(conj D(conj B(conj _ _))).
- intros i _;unfold gas_cell;now rewrite E.
- intros hp P;exists hp;split;[unfold heap_ptr_at;rewrite G;exact P|split;[lia|intros;now rewrite E]].
Qed.

Lemma stable_warm_heap {F}(s t:state 64 F)msg hp stop:
table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->stable_warm s t msg.
Proof.
intros[Ptr Pt Al Span BG TG D B K] Fit.
refine(conj D(conj B(conj _ _))).
- intros i I;unfold gas_cell;apply K;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h P;unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
exists stop;split;[exact Pt|split;[lia|]].
intros ws Rows Live r InR b len a Seg [Low End].
pose proof(ready_segments_below s h r b len (Live r InR) Seg);apply K;lia.
Qed.
End Qz261f.

Module Qz2620.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz6aa Qz178b Qzd4 Qz3 Qz1 Qz4a Qz18 Qzefe Qzf0d Qz670 Qzc08 Qz64c Qz261f Qz6a5 Qz159 Qzd60 Qz8c5 Qz1e0c.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Theorem stable_warm_set {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
((List.In spec tx_rows /\gas_cell s tx(record_offset spec)=Word dst) \/
(List.In spec(block_rows++[account_index_table]) /\gas_cell s bs(record_offset spec)=Word dst)) ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->stable_warm s t msg.
Proof.
intros R Owner Hit M T K V Run.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(conj Dom(conj Byte(conj _ _))).
- assert(Target:exists q,List.In q((old++fresh)++warm) /\dst=table_address q).
{ destruct Hit as[(I & Slot)|(I & Slot)].
- destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (_ & Field) & _).
exists q;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|congruence].
- destruct(row_binding_member s bs _ _ spec Block I)as(xs & q & ys & Eq & (_ & Field) & _).
exists q;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|congruence]. }
destruct Target as(q & I & ->).
destruct(Bounds _ _ Owner)as(Lo & Size & Hi).
intros i Off;apply(reusable_set_segment s t hp q key value ret (proj1(proj1 Gr q I)) Ptr Max M T K V Run fence _ _ Lo Size Hi
(proj1(apart_as_segments owns q)(proj2(proj1 Gr q I)) _ _ Owner)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(setter_keeps_frontier (w2n hp)s t _ M (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
exists top;split;[exact Pt|split;[exact More|]].
destruct Hit as[(I & Slot)|(I & Slot)].
+ exact(transaction_set_keeps_warm_rows s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
+ exact(block_set_keeps_warm_rows s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
Qed.
End Qz2620.

Module Qz2621.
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
Import Qz8c3 Qzd65 Qz6aa Qzd4 Qz3 Qz1 Qz8d5 Qz18 Qzf19 Qz54 Qze97 Qz5 Qzc08 Qz261f Qz2620 Qz6a5 Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma stable_warm_frame {F}(s t:state 64 F)msg:
state_frame t=state_frame s ->stable_warm s t msg.
Proof.
intro E;exact(stable_warm_data s t msg(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.

Lemma stable_account_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->has_word s(strlit "addr")addr ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
stable_warm s t msg.
Proof.
intros R0 M K Run.
pose proof R0 as(h0 & os & fs & ws & H0 & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx0 & _).
destruct(row_binding_member s tx tx_rows fs (Build_record_table 8 20 24 32) Tx0 (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) TG Slot K Run)
as(en & fin & rv & Tab & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 8=Word(table_address item)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address item));rewrite Entry;exact(proj2 Slot). }
refine(stable_warm_trans s en t msg (stable_warm_frame _ _ _ Entry)
(stable_warm_trans en fin t msg _ (stable_warm_frame _ _ _ Exit))).
refine(stable_warm_set en fin bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
(Build_record_table 8 20 24 32) _ addr (n2w 1) rv
(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R0) _
(or_introl(conj (or_introl eq_refl) Cell)) Me Tab Key V Body).
right;auto.
Qed.

Lemma stable_block_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
stable_warm s t msg.
Proof.
intros R M Run.
pose proof R as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Bl & _).
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ os account_index_table Bl Mem)as(pre0 & item0 & post0 & _ & (Slot & _)).
destruct(returning_block_mark s t bs _ ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en bs 72=Word(table_address item0)).
{ change(gas_cell(state_frame en)bs 72=Word(table_address item0));rewrite Entry;exact(proj2 Slot). }
refine(stable_warm_trans s en t msg (stable_warm_frame _ _ _ Entry)
(stable_warm_trans en fin t msg _ (stable_warm_frame _ _ _ Exit))).
refine(stable_warm_set en fin bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
account_index_table _ key (n2w 1) rv
(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R) _
(or_intror(conj Mem Cell)) Me T K V Body).
right;auto.
Qed.
End Qz2621.

Module Qz2622.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qzd65 Qzd4 Qz3 Qz1e66 Qz1 Qz4a Qzd52 Qz18 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz1395 Qzdd3 Qz1eae Qze97 Qz152e Qz1828 Qz670 Qzc08 Qz261f Qz2621 Qz2620 Qz6a5 Qz159 Qz129f Qz129d Qz8c5.
Open Scope N_scope.
Lemma stable_warm_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop buf bytes:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
message_table_regions bs pl rows n bo arr tx log builder fence first buf bytes ->
w2n buf+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+bytes<=w2n a) ->memory t a=memory s a) ->stable_warm s t msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & Warm & Gr & _) H P Le Own Before D B Keep.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(conj D(conj B(conj _ _))).
- intros off [->| ->];unfold gas_cell;apply Keep;try right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg [Low End].
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ Binding Warm Live (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _ (or_intror I)))as(Ready & Apart).

specialize(Apart buf bytes base len Own Seg).
pose proof(ready_segments_below s hp r base len Ready Seg).
unfold segment_apart in Apart;apply Keep;lia.
Qed.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem stable_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
stable_warm s t msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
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

refine(stable_warm_trans s z t msg _ (stable_warm_trans z last t msg _ (stable_warm_frame last t msg End))).
- exact(stable_warm_owned s z bs pl rows n bo arr tx log builder msg fence first hp stop log journal_bytes Tables Ptr Stop (proj1 Span)
Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
- refine(stable_warm_set z last bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
account_row tab key value rv (proj1 Layout) _ (or_introl(conj Member Slot))
(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Visit) At) Tab Key Value Eval).
right;auto.
Qed.
End Qz2622.

Module Qz2623.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qz229a Qz225c Qz182f Qz242f Qz1839 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz184 Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qzf19 Qz54 Qz55 Qzed2 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz1ea9 Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import Qz233a Qz261f Qz2621 Qz2622 Qz2620.
Theorem reserved_address_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
has_word en(strlit "addr")ca ->reserved_address_key s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations s t bs tx msg fence first /\
stable_warm s t msg.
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
pose proof(reserved_address_key_row z bs tx msg fence first ca account_row stop row
(reserved_address_key_keep s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot z base off(table_address q) ->truncate_row z stop q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(resident_tx_indexes z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(resident_tx_fields z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(runtime_msg_state_frame last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(read_indexes_state_frame last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(transaction_field_floor_frame s t tx Floor);intros spec MemberSpec.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell s tx(record_offset spec)).
rewrite End;change(gas_cell last tx(record_offset spec)=gas_cell s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(linked_transaction_field_data last t tx spec(f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & _).
exact(preserve_reservations_frame last t _ _ _ _ _ End X
(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- refine(stable_warm_trans s z t msg _ (stable_warm_trans z last t msg _ (stable_warm_frame last t msg End))).
+ exact(stable_warm_owned s z bs pl rows n bo arr tx log builder msg fence first hp stop log journal_bytes Tables Ptr Stop (proj1 Span)
Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
+ refine(stable_warm_set z last bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
account_row (table_address row) ca value rv (proj1 Layout) _ (or_introl(conj Member Slot))
MapZ Tab Key Value Eval).
right;auto.
Qed.
End Qz2623.

Module Qz2624.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz1f0c Qz1c13 Qz225f Qz229a Qz261d Qz2430 Qz22eb Qz1c32 Qz1f1e Qz225b Qzd4 Qz3 Qz1e67 Qz1eaf Qz1 Qz184e Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz1e Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz261c.
Import Qz1ebf Qz233a Qz2623.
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

Theorem commit_journal_layout_local_reserved (start en t:S) floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached Qz1e.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->read_indexes u bs tx ->transaction_fields_after_record u tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
Rows v /\Cache v) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->(separated_block_account_key bs ca \/reserved_address_key en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
(separated_block_account_key bs ca \/reserved_address_key st bs tx msg fence first ca) /\Rows st /\Cache st).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Read & Ru & Cu);split.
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
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ K).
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
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Read & Ru & Cu).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(account_journal_preserves_local_reserved start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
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
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+ destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(reserved_address_key_keep u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)].
destruct Read as[Sep|Created];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0)))))))as(_ & _ & _ & _ & _ & Result).
exact Result.
Qed.

Theorem commit_journal_layout (start en t:S) floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached Qz1e.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->read_indexes u bs tx ->transaction_fields_after_record u tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
Rows v /\Cache v) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->readable_key bs tx msg fence first en ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap.
intros R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
exact(commit_journal_layout_local_reserved start en t floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M At Low Base Span (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)
R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr (readable_reserved _ _ _ _ _ _ _ CK) Run).
Qed.
End Qz2624.

Module Qz2625.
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
Import Qz1ef9 Qz1f0a Qz1c13 Qz261c Qz216a Qz2121 Qz1f1e Qz3 Qz17c Qz1 Qz16fa Qz156e Qz1386 Qz184e Qzd52 Qz18 Qz2ac Qz81 Qze97 Qz5 Qz670 Qzc08 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Theorem directory_delete_cache_local {F}(start s t:state 64 F) key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")address ->has_word s(strlit "key")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
journal_cache_gap log L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
reached Qz1e.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K (prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _) Base Span Cache Gap RM At Run.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(h0 & r & rws & _ & _ & OuterId & Dir & _).
pose proof Dir as(_ & Slot & _ & _ & H0 & _ & J & Cap & (Tr & _) & _).
pose proof(heap_fold s hp h0 H H0)as ->.
assert(Tout:has_word s(strlit "t")(table_address r))by(rewrite OuterId;exact T).
pose proof(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 r Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 Tr))as Ir.
destruct(slot_write_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
set(active:=(old++fresh)++warm)in *.
set(rest:=remove_address r active).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:reusable_instance_group s hp owns(r::(L++rest))).
{ apply(group_sub s hp owns(L++active));[|exact Gr].
intros q [<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(remove_spec _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->table_address r<>table_address q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))]. }
assert(Post:forall top row,heap_ptr_at t top ->w2n hp<=w2n top ->table_address row=table_address r ->
reusable_instance_group t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\table_address q=table_address m).
{ intros m I;destruct(classic(table_address m=table_address r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply remove_spec;auto|reflexivity]. }
assert(G:reusable_instance_group t top owns(L++row::rest)).
{ apply(group_sub t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(slot_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L (row::rest) ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
destruct(jdel_group Qz1e.entry_call start s t hp log r key rn ret owns (L++rest) M At H Fit J Cap N Tr Tout K Group Diff Bounds Log Run)
as(top & Pt & Grow & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top r Pt Grow eq_refl Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jdel,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run) Dom Byte).
Qed.

Theorem directory_delete_cache {F}(start s t:state 64 F) key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")address ->has_word s(strlit "key")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
reached Qz1e.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K R Base Span C Gap.
exact(directory_delete_cache_local start s t key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K R Base Span C (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.
End Qz2625.

Module Qz2626.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import extra.
Import panProps.
Import Qzd65 Qzd4 Qz3 Qz17c Qz1 Qzd62 Qzd57 Qz1678 Qz1675 Qz16f9 Qz16fa Qz16f0 Qz1664 Qz1386 Qz16b9 Qz184e Qzd5e Qzd52 Qz1524 Qz16e5 Qz1551 Qz1556 Qzeb3 Qz18 Qz2ac Qzd5d Qz81 Qzed2 Qze9a Qz154e Qz11ab Qz12cb Qze9f Qze99 Qz5 Qz670 Qzc08 Qz1522 Qz159 Qzeed Qzebc Qz4f.
Import lemmas.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Theorem jdel_directory_rows {F} root(start s t:state 64 F) addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached root start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")address ->has_word s(strlit "key")addr ->P s ->
(forall hp outer rws,transaction_storage_directory s tx hp log kbuf outer rws ->
w2n tx+72<=w2n(table_address outer) /\ordered_journal_updates(function_body guestFn_jdel)s log) ->
P t.
Proof.
intros P Ms Tx Low Before After At Run T K Live Ext.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & FloorKeep).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & Slot & _ & _ & H0 & _ & Jl & Jc & Sd & _).
pose proof(heap_fold s hp h0 H H0)as ->.
destruct(Ext hp outer rws Dir)as(TxO & Ord).
pose proof Sd as(TrO & LogO & _).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
set(G:=L++items)in *.
assert(Io:List.In outer items)by exact(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO)).
assert(IoG:List.In outer G)by(apply in_or_app;right;exact Io).
assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Tout:has_word s(strlit "t")(table_address outer))by(rewrite Id;exact T).
assert(TgO:journal_targets s log(w2n rn)(known_journal_table s tx(table_address outer)rws)).
{ rewrite Id;apply(jt_registry s tx log address prior rws);[intros p0 Rp;apply Reg;exact Rp|exact Tg]. }
destruct(journal_delete_rollback_directory s t bs pl rows n bo arr tx log builder msg fence first hp outer rws kbuf addr ret rn
R Before After TxO M Tout K Dir N Cap TgO Ptr Keys Inner Low Ord Run)
as(top & c & Ht & Le & Nt & Capt & _ & Dir' & Tgt & Ptrt & Keyst & Innert).
set(Region:=fun b len=>(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q G /\table_address q<>table_address outer /\instance_segments q b len).
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,instance_segments q c0 k ->88<=w2n c0 /\24<=k /\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->contained_word b len x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_ & _ & B3);unfold contained_word in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_ & _ & B3).
pose proof(proj2(proj1 Gr q I)log journal_bytes b len Ol Sg)as Sp.
unfold contained_word,segment_apart in *;split;lia. }
assert(OutO:forall b len x,Region b len ->contained_word b len x ->~instance_cell outer x).
{ intros b len x Rg Cx(b' & n' & Sg & C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sq)]]].
- pose proof(proj2(proj1 Gr outer IoG)bs 80 b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)tx 72 b' n' Otx Sg)as Sp;unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2 Gr outer q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold contained_word,segment_apart in *;lia. }
destruct(tx_dir_rows s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & NDa).
assert(Eo32:table_address outer=table_address f32)by(pose proof(proj2 Slot)as Sl;rewrite S32 in Sl;injection Sl as E0;exact(eq_sym E0)).
set(Q:=fun u:state 64 F=>owner_hist u tx log /\(forall b len x,Region b len ->contained_word b len x ->memory u x=memory s x) /\
exists stop,heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\truncate_row u stop outer).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox & Kx & stop & Px & Ax & Sx & Trx);split;[exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold heap_ptr_at;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(truncate_row_data x y stop outer Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)TrO)))]]).
destruct(jdel_hist_actual_gen2 Q root start s t bs pl rows n bo arr tx log builder msg fence first hp rn address addr ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot & Kt & stop & Pt & At' & Span & Trt).
{ intros en u v Ncap OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:truncate_row en top0 outer).
{ apply(truncate_row_raise_bound en hp top0 outer);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp outer TrO DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp outer b len TrO Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(journal_before_linked_row s hp log outer TrO LogO log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address outer))by(rewrite Id;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+journal_bytes<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=journal_capacity).
{ rewrite<-(n2w_w2n rn)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;change journal_capacity with 524288 in Ncap;lia]. }
assert(TxCell:forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off).
{ intros off Lo;unfold gas_cell.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Wa:w2n(tx+n2w off)%w=w2n tx+off)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(Own:forall off r0,List.In off[16;48;64] ->gas_cell en tx off=Word(table_address r0) ->truncate_row en top0 r0 ->apart_from(instance_segments r0)outer).
{ intros off r0 Iof Gc Tr0.
assert(Ex:exists f,List.In f fresh /\gas_cell s tx off=Word(table_address f) /\table_address f<>table_address outer).
{ rewrite Eo32;cbn[List.In]in Iof;destruct Iof as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];
(split;[assumption|split;[assumption|]]);intro E0;rewrite E0 in NDa;
inversion NDa as[|x1 l1 N1 NDb];subst;inversion NDb as[|x2 l2 N2 NDc];subst;inversion NDc as[|x3 l3 N3 NDd];subst;
inversion NDd as[|x4 l4 N4 NDe];subst;cbn in *;tauto. }
destruct Ex as(f & If & Sf & Nf).
assert(IfG:List.In f G)by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;exact If).
destruct(O hp rn H N off Iof)as(r & Sr & Trw & Apl & _).
assert(Erf:r=f).
{ rewrite Sf in Sr;injection Sr as E0;exact(reusable_address_unique s hp hp r f(proj1 Trw)(proj1(proj1 Gr f IfG))(eq_sym E0)). }
subst r.
assert(Trf:truncate_row en top0 f).
{ apply(truncate_row_raise_bound en hp top0 f);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp f Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp f b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
rewrite TxCell in Gc by(cbn in Iof;destruct Iof as[<-|[<-|[<-|[]]]];lia).
rewrite Sf in Gc;injection Gc as Ea.
rewrite(reusable_address_unique en top0 top0 r0 f(proj1 Tr0)(proj1 Trf)(eq_sym Ea)).
exact(proj2 Gr outer f IoG IfG(fun E0=>Nf(eq_sym E0))). }
assert(ApTx:apart_from(fun b n0=>b=tx /\n0=72)outer)by(intros b n0 c0 k[-> ->]Sg;exact(proj2(proj1 Gr outer IoG)tx 72 c0 k Otx Sg)).
split;[|split].
- exact(nonowner_hist_fwd en u tx log(rn+n2w 1)%w top0 outer addr v true OHen H0e A0e(proj2 S0e)Cen Men(proj1 Tre)Tn' Kn
(fun Hf=>ltac:(discriminate Hf))Tx TxTop Low LogTop Cc
ApTx
(journal_before_linked_row s hp log outer TrO LogO)Own Run2 Cu).
- pose proof(runtime_delete_writes en u outer top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x Rg Cx;rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1 & B2);exact(OldEn x B1 B2).
- destruct(linked_member_delete en u top0 outer v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct & Lt).
exists top0;split;[unfold heap_ptr_at in *;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq & Wq & Wide & _);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
pose proof Dir' as(Ts' & _ & _ & Atp & Htp & Ltp & _).
pose proof(heap_fold t stop top Pt Htp)as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qz17c.run_keeps_key _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ts,Ts';reflexivity).
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L outer outer top Lay Gr Ne Io Pt At' Span Gbs Gts Dom Byt Kt
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt & Et).
exists prior;split;[exists c|exact FloorKeep];refine(conj Nt(conj Capt(conj _(conj _(conj Rt(conj Ot(conj Et Cv))))))).
- exists top,outer,rws;split;[exact Reg|split;[lia|split;[exact Id|split;[exact Dir'|split;[exact Ptrt|split;[exact Keyst|exact Innert]]]]]].
- rewrite<-Id;apply(jt_registry t tx log(table_address outer)rws prior);[intros p0 Rp;apply Reg;exact Rp|exact Tgt].
Qed.
End Qz2626.

Module Qz2627.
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
Import Qzd65 Qz1f0a Qz1c13 Qz184c Qz184f Qz1837 Qzd4 Qz3 Qz2b5 Qz1 Qz1569 Qz1665 Qz1386 Qz184e Qzd52 Qz1ba Qz18 Qzdf7 Qzdf2 Qz1c4d Qz36e Qzed2 Qzefe Qz1829 Qze99 Qzf0d Qz129c Qz5 Qz670 Qz12ab Qzc08 Qz8f2 Qz185a Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma scan_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_htab_set,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_htab_set)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.




Lemma scan_mutable {F}(s t:state 64 F) bs tx msg fence first(owns:word 64->N->Prop) hp0 row key tab ret:
runtime_tables_owning s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->has_word s(strlit "t")tab ->gas_cell s tx(record_offset row)=Word tab ->
has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
List.In (record_offset row) [8;24;40;56] -> heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
Proof.
intros Tables Member M T Field Key V Body.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
pose proof(proj2 Slot)as WordAt;rewrite Field in WordAt;injection WordAt as ->.
pose proof(proj1(proj1 Group item In))as Re.
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite <-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(reusable_set_segment s t hp item key (n2w 1) ret Re H Limit M T Key V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Theorem scan_mark_layout {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret:
let buf:=block_key_address bs in
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws row kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->storage_key_order bs tx ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s tx 24=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")buf ->
has_word s(strlit "value")(n2w 1) ->Rows s ->Cache s ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t /\Cache t.
Proof.
intros buf RowsP Cache M Order After (Ready & Index & Floor & Links) Field T K V Rows Prefix Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;now left).
destruct(Links spec Member)as(hp & item & H & Slot & Row).
change(gas_cell s tx 24=Word(table_address item))in Slot.
rewrite Slot in Field;injection Field as <-.
pose proof Ready as(h & _ & _ & _ & Ptr & Al & Limit & _).
pose proof(heap_fold s hp h H Ptr)as E;subst h.
assert(Size:table_bytes item=52).
{ destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first spec (table_address item) Ready Member Slot)
as(h & actual & Hp & _ & Addr & Binding & Actual & _).
pose proof(heap_fold s hp h H Hp)as E;subst h.
rewrite <-(reusable_address_unique s hp hp actual item Actual (proj1 Row) Addr).
exact(proj1(proj2 Binding)). }
assert(Query:supported_set_key(table_address item)(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))buf hp(table_bytes item)).
{ left;left;apply(installed_storage_key_below_transaction_field s bs tx spec item Floor Member (proj2 Order) Slot);lia. }
split.
2:{ exact(cache_supported_set s t ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields spec item hp buf (n2w 1) ret
Prefix Member Slot Row H Al Limit Query M T K V Run). }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first O transaction_fields spec item hp buf (n2w 1) ret
Tables BsR TxR MsgR Member Slot Row H Al Limit Query M T K V Run)
as(stop & target & Stop & (Grow & _) & _ & _ & _ & Own & Keep).
pose proof(scan_mutable s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run
(or_intror(or_introl eq_refl)) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Stop Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(scan_journal_globals s t _ (proj1 M) Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz2627.

Module Qz2628.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz1f1a Qz1c13 Qz1cfe Qz1c46 Qzd4 Qz3 Qz1ead Qz16e8 Qz1 Qz318 Qz16a Qz184e Qz12a4 Qzd52 Qz18 Qzdf7 Qze78 Qze89 Qz123e Qze1 Qz31e Qze38 Qz81 Qz1eab Qz55 Qz5 Qz12ab Qz8f2 Qz1eb3 Qz6ac Qz173 Qz1e69.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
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


Theorem scan_prefix_layout {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L ws item kb:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Rows en ->Cache en ->reached clear_storage en storage_clear_delete_call caller ->
(forall z t ret tab,reached clear_storage en table_set z ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
gas_cell z tx 24=Word tab ->has_word z(strlit "t")tab ->has_word z(strlit "key")(block_key_address bs) ->
has_word z(strlit "value")(n2w 1) ->Rows z ->Cache z ->
evaluate(table_set,z)=(Some(panSem.Return ret),t) ->Rows t /\Cache t) ->
Rows caller /\Cache caller.
Proof.
intros Rows Cache Map (Ready & Reads & Floor & Linked) Order Key High After R0 C0 At Setter.
set(P:=fun s=>Rows s /\Cache s).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Rs & Cs);split.
- refine(operand_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rs).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- exact(cache_data_eq s t ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Cs). }
assert(Seed:P en)by exact(conj R0 C0).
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
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz & Cz).
exact(Setter z t ret tab Entered Tz Field T (clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter) V Rz Cz Run).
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
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz & Cz).
split.
* exact(key_buffer_rows z t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
(proj1 Order) High After Names Domain Byte Words Rz).
* exact(cache_code_key_frame z t ws item kb bs pl rows n bo arr tx log builder msg fence first Cz Order Names Domain Byte Words).
Qed.
End Qz2628.

Module Qz2629.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1f1a Qz1c13 Qz2624 Qz2625 Qz2626 Qz2627 Qz2628 Qz1cfe Qz22eb Qz1f1e Qz8b7 Qzd4 Qz3 Qz16e2 Qz1ead Qz1 Qz25db Qz184e Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz1eb3 Qz6ac Qz6a5.
Import Qz261c.
Import Qz1ebf Qz233a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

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
Theorem clear_layout_local start u t ret L ws item kb:
mapped start ->reached Qz1e.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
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
exact(Same u t Early Domain Byte(conj Ru Cu)).
- assert(Pre:P caller).
{ refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(scan_mark_layout x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered) Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).
refine(Same last t(f_equal (@memory_globals _) Exit)(f_equal memaddrs Exit)(f_equal be Exit)_).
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
destruct(directory_delete_facts z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(path_mapped _ _ _ _ M Path) Before After High T K (ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))
as(_ & _ & _ & Updates).
pose proof(jdel_directory_rows Qz1e.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
M ltac:(lia) ltac:(lia) Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(directory_delete_cache_local start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb
M Before ltac:(lia) After T K Rz Base Span Cz Gap RM Path Eval).
Qed.

Theorem clear_layout start u t ret L ws item kb:
mapped start ->reached Qz1e.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(clear_layout_local start u t ret L ws item kb
M Visit Base Span (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.

Theorem commit_layout_local_reserved start u t ret ca L ws item kb:
mapped start ->reached Qz1e.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->(separated_block_account_key bs ca \/reserved_address_key u bs tx msg fence first ca) ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After (RM & Index & Floor & All) Key Ru Cu Arg Read Run.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(commit_journal_layout_local_reserved start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia) Base Span Gap Ru Cu _ (path_mapped _ _ _ _ M Visit) RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
exact(clear_layout_local start x y v L ws item kb M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval).
Qed.

Theorem commit_layout_local start u t ret ca L ws item kb:
mapped start ->reached Qz1e.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->readable_key bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After Live Key Ru Cu Arg Read Run.
exact(commit_layout_local_reserved start u t ret ca L ws item kb M Visit Base Span Gap Order High After Live Key Ru Cu Arg
(Qz261d.readable_reserved _ _ _ _ _ _ _ Read) Run).
Qed.

Theorem commit_layout start u t ret ca L ws item kb:
mapped start ->reached Qz1e.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->readable_key bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(commit_layout_local start u t ret ca L ws item kb
M Visit Base Span (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.
End Loss.
End Qz2629.

Module Qz262a.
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
Import Qzd65 Qz1c13 Qz23b5 Qz23b0 Qz20b4 Qz8b7 Qz156a Qz1386 Qz44f Qz184e Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma fresh_row_frame {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,log_row_cell bs tx msg log (L++(old++fresh)++warm) a ->memory t a=memory s a) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep (stop & Pt & At & Span).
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

(* The fresh allocator proof only needs the bounds on old cells. It does
   not need an active stack while the child message is being built. *)
Theorem fresh_layout {F}(x z:state 64 F)hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb:
let builder:=BuilderKeyBuffer buf in
fresh_output x z hp stop ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Out Floor WsLow Before After Rows Cache.
split.
2:{ exact(fresh_cache x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor ws item kb WsLow Cache). }
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After (fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _ (fresh_globals _ _ _ _ Out (strlit "bs")ltac:(discriminate)) (fresh_globals _ _ _ _ Out (strlit "ts")ltac:(discriminate)) _ (ex_intro _ stop(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))))).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(fresh_low _ _ _ _ Out);
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qz262a.

Module Qz262b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qzd65 Qz1f0b Qz1c13 Qz229a Qz2180 Qz22eb Qz25ee Qz25ef Qz6aa Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz23 Qzd52 Qz12bc Qz184 Qz18 Qzc0c Qz5d5 Qzd5d Qz81 Qz11c8 Qz129a Qzed2 Qze3 Qz1293 Qze97 Qz5 Qz12ab Qzc08 Qz1e Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.

Import ListNotations.
Local Opaque evaluate guestAst guest_table.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ read_indexes s bs tx ->w2n key+27<=w2n bs+80 ->lookup_key s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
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
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Theorem transfer_getter_layout input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo items key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
let C:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)y ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables y bs pl rows n bo arr tx log builder msg fence first ->
has_word y(strlit "addr")key ->readable_key bs tx msg fence first y key ->
R y ->C y ->R z /\C z.
Proof.
intros D start main builder R C Sys Path U P Run Bound Work Sponge Before After (Tables & Ix & _) A Key Rows Cache.
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key (conj Tables Ix) Low)|now left]. }
destruct(key_facts_of_lookup y bs tx key Ix Mode)as(Kp & Kb).
split.
+ exact(get_account_rows input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound Sponge Before After key Kp Kb A Rows).
+ exact(get_account_cache input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(created_key_reads y bs tx msg fence first key
New Ix)as(Tx & Bl).
split.
+ exact(resident_getter_rows input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+ exact(resident_getter_cache input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
Qed.
End Qz262b.

Module Qz262c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12a7 Qz82 Qz4f5 Qz1c6 Qzd4 Qz3 Qz1 Qz12a0 Qz18 Qzc20 Qz2ac Qz54 Qz55 Qze1 Qz81 Qz679 Qz5 Qz12ab Qz12b Qz159 Qzddd Qz173 Qz12a8 Qz8f Qz4f.

Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem receiver_balance_heap_keys {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);intros name Diff;rewrite Names,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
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
Import Parameters.
Import Qz109d.
Import Qz3 Qz1eb6 Qz1 Qz1eba Qz1eb9 Qzd52 Qz7ca Qze0 Qz18 Qzdf7 Qz2ac Qz320 Qz123e Qz55 Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz8f2 Qz6ac Qz173.

Import Qz262c.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qz109e Qz1eb7 Qz12aa Qz12a9 Qzddd Qz159 Qz4f Qz150a Qze89 Qz473.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzd7f Qz54.
Local Opaque guest_table.
Theorem transfer_heap_keys {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(receiver_balance_heap_keys s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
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
Import Ast HostMemory.
Import SourceSemantics.

Import Qz1c13 Qz220f Qz2258 Qz220a Qz24cd Qz229a Qz24cf Qz2629 Qz262a Qz2616 Qz2453 Qz2618 Qz23b0 Qz21ab Qz22eb Qz2209 Qz225e Qz220e Qz182f Qz1f39 Qz262b Qz262d Qz225b Qz2151 Qz8b7 Qz3 Qz1eb6 Qz1 Qz150a Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qz11c8 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1e69 Qz1eb8 Qz1ec3.
Import Qz2617.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem transfer_layout input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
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
Step fin.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>Step x /\ R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qz1c13.cache_prefix origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qz11c8.witness_cache_after_workspaces start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
refine(proj1 (_:P fin)).
apply(transfer_heap_keys en fin P value M (conj Initial(conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Old & Tables & Word);split.
{ apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x (_ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My (Old & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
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
- intros site args Here x body ls rt r y At (Old & Tables & Word) Enter Run Flow.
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
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(transfer_getter_layout input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time (Work ws item Prefix) Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Old & Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
split.
{ pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,has_word u(strlit "addr")key /\readable_key bs tx msg fence first u key).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)]. }
destruct Addr as(key & A & Read).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run). }
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz262e.

Module Qz262f.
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
Import Qz1e51 Qz1cfc Qz2616 Qz2618 Qz24c5 Qz2253 Qz24cb Qz22eb Qz182f Qz1f39 Qz262e Qz105f Qz10d5 Qzd54 Qz8b7 Qz3 Qz17c Qz1 Qz450 Qz44f Qz1a9 Qz32a Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz18 Qzdf7 Qz2ac Qz5d5 Qz8eb Qze1 Qz31e Qz1d56 Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2 Qz6ac.
Import Qz2617.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_packet_layout input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->Step t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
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
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(transfer_layout input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem destruct_move_layout input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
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
Step x ->Step z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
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
exact(move_packet_layout input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)).
Qed.
End Qz262f.

Module Qz2630.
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
Import Qz2617 Qz2207 Qz21fe Qzd4 Qz3 Qz1f4a Qz4a Qzde Qz1376 Qz8b1 Qz18 Qz1350 Qz1044 Qz81 Qz5 Qz670 Qzc08 Qz1e Qz159 Qz4f.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

(* Account writes before emit_transfer_log can move the heap cursor.
   Only the vector header and the separation of the protected word
   from the original allocation need to survive that prefix. *)
Lemma separated_vector_frame {F}(s x:state 64 F)ev rec l a:
full_packet s ev rec ->frame_record ev ->gas_cell s ev 88=panSem.Word l ->
log_header_frame s x ev ->w2n a+8<=scratchStart ->
(forall data cap,gas_cell s l 0=panSem.Word data ->gas_cell s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->
w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
owned_merge_log x ev (fun p=>p=a \/p=(ev+n2w 88)%w).
Proof.
intros (tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Ptr & Len & Cap) & Floor & Gap & Pos & Fit & Top & _) & _)
(_ & Roof & _) Name (Pub & Head) Low Away.
rewrite Name in Slot;injection Slot as <-.
change scratchEnd with 2965299200 in Roof.
specialize(Head l Name).
exists l,data,n,cap;split;[exact(eq_trans Pub Name)|].
split;[unfold vector_words;repeat split;rewrite Head by(cbn;auto);assumption|].
refine(conj Floor(conj Gap(conj Pos(conj Fit(conj Top _))))).
intros p Choice Cell.
destruct Cell as[(i & I & ->)|Range].
- assert(Bd:i<=16)by(cbn in I;lia).
destruct Choice as[E|E];apply(f_equal w2n)in E;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct Choice as[->| ->].
+ destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Away data cap Ptr Cap ltac:(pose proof(w2n_lt l);lia) D);lia.
+ rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem emitter_row_word input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
destruct_gap s bs pl bo tx log msg fence L item ->
List.In r L ->instance_segments r b len ->contained_word b len a ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit Low (_ & Apart) I Seg Cell Run.
refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit Low _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
assert(Alloc:packet_allocations s ev data (8*cap)).
{ right;exists l,cap;auto 8. }
specialize(Apart ev E r I data _ b len Alloc Seg).
unfold segment_apart in Apart;unfold contained_word in Cell;lia.
Qed.
End Qz2630.

Module Qz2631.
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
Import Qz1c09 Qz2207 Qz2630 Qz21fe Qz21ab Qz21ad Qz1f39 Qz2151 Qzd4 Qz3 Qzde Qz1376 Qz8b1 Qz18 Qz81 Qz5 Qz670 Qz1e Qz159 Qz4f.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Theorem emitter_cache_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item b len:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->w2n bs<=w2n msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
live_cache s ws item ->live_cache x ws item ->cache_regions ws item b len ->contained_word b len a ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit BM
(w & row & L & _ & _ & Placed & Loc & Prefix & _) ((Res & _) & Clear & _) Seed
(h & Ptr & _ & _ & Ws & Cache) Seg Cell Run.
destruct(live_cache_unique s ws item w row Seed (proj1 Prefix))as(-> & ->).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(cache_regions_fit x hp ws item Ws Cache b len Seg)as(_ & _ & End).
unfold contained_word in Cell.
refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit ltac:(lia) _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
destruct(Res ev E l data cap Slot Data Size Small Heap)as(Above & _).
destruct Seg as[(-> & ->)|Seg].
+ destruct(cache_slot_below_block s ws bs item Seed Placed);lia.
+ destruct(Loc b len Seg)as[Before|After];[lia|].
assert(Apart:segment_apart data (8*cap) b len).
{ apply NNPP;intro Bad;apply(Clear ev E).
exists ws,item,data,(8*cap),b,len;split;[exact Seed|split;[right;exists l,cap;auto 8|auto 8]]. }
unfold segment_apart in Apart;lia.
Qed.
End Qz2631.

Module Qz2632.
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
Import Qz2207 Qz2630 Qz21fe Qz20b4 Qz182f Qz1f47 Qzd4 Qz3 Qzde Qz1376 Qz8b1 Qzd52 Qz1321 Qz18 Qz81 Qz1981 Qze97 Qz5 Qz670 Qz1e.
Open Scope N_scope.

Import ListNotations.

Local Opaque guest_table evaluate.

Lemma emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->reserved_log s bs tx msg fence first ev ->
preserves_reservations s x bs tx msg fence first ->
runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
log_row_cell bs tx msg log ((old++fresh)++warm)a ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live L Head After Res Pres Lay A Run.
pose proof(lookup_layout_below x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
pose proof Lay as(Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd).
assert(Low:w2n a+8<=w2n hp)by(destruct A as[Cell|J];[now apply Below|unfold contained_word in J;lia]).
refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex Hp Hi Low _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr L Head _ _).
- change(w2n hp<=scratchStart)in Hi;lia.
- intros data cap Data Size Small Heap.
destruct(Res l data cap L Data Size Small Heap)as(Above & owns & Rt & O).
destruct A as[A|J];[|unfold contained_word in J;lia].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ (Pres owns Rt) O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
End Qz2632.

Module Qz2633.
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
Import Qz1ef9 Qz1c09 Qz2617 Qz2631 Qz2207 Qz21fc Qz2632 Qz249c Qz2630 Qz20b4 Qz21ad Qz256e Qz1f39 Qz8b7 Qzd4 Qz3 Qz17c Qz2b5 Qzde Qz1376 Qz8b1 Qzd52 Qz1321 Qz18 Qz2ac Qz81 Qz1828 Qz5 Qz670 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Theorem emitter_layout input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
pending_reservations s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & Align & Lim & BT & TF & FM & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(transfer_log_frontier x t _ hp ret (or_introl eq_refl) Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After (proj1(proj1 Packet) ev E) (Pres (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))) Lay Cell Run). }
split.
- refine(emitter_rows_post x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;destruct I as[<-|[<-|[<-|[]]]].
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_n") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_cap") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
+ intros a [[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold log_row_cell,lookup_layout_cell;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(ready_segments_below x hp r b len (proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))) Seg)as End.
exact(emitter_row_word input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(unfold contained_word in Cell;lia) Gap I Seg Cell Run).
- split.
+ pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame x t hp top ws item C0 (proj1 Span) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_emit_transfer_log,x)(proj1 Mx) eq_refl _ _ Run).
* intros base len a R W.
exact(emitter_cache_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item base len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(lia) Layout Packet (proj1 Prefix) Cx R W Run).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K))).
Qed.
End Qz2633.

Module Qz2634.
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
Import Qz1cfc Qz2617 Qz2212 Qz2618 Qz2249 Qz24e2 Qz2633 Qz2217 Qz21ad Qz24d3 Qz22eb Qz182f Qz1f39 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_layout input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz81.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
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
refine(emitter_layout input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After Layout Good _
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Call).
intros _ owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
Qed.
End Qz2634.

Module Qz2635.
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
Import Qz1c09 Qz2617 Qz249c Qz21ab Qz20b4 Qz21ad Qz1f47 Qz1f39 Qz2151 Qz8b7 Qz1f4a Qz8b1 Qzd52 Qz1ba Qz1321 Qz1981 Qze97 Qz1828 Qzf0d Qz5 Qz670 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

(* A call summary names the writable parts of the old packet.
   Fresh heap allocations need no individual frame lemmas. *)
Theorem packet_write_layout {F}(start s x t:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(X:word 64->N->Prop) cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
active_child s ev ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
Step x ->heap_ptr_at x cursor ->heap_ptr_at t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->packet_allocations s ev base len /\w2n msg+176<=w2n base /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->Step t.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(Hp & Align & Lim & BT & TF & FM & F4 & F5 & BG & TG & L1 & L2 & L3 & Gr & _).
assert(cursor=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs") ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts") ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(lookup_layout_below x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold contained_word in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_ & Above & owns & Rt & O).
destruct A as[A|J];[|unfold contained_word in J;lia].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split.
- refine(emitter_rows_post x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;apply Keys;cbn in I|-*;tauto.
+ intros a [[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold log_row_cell,lookup_layout_cell;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(ready_segments_below x hp r b len (proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))) Seg)as End.
apply Frame;[unfold contained_word in Cell;lia|].
intros d size Hit.
pose proof(proj2 Gap ev E r I d size b len (proj1(Owned d size Hit)) Seg)as Clear.
unfold segment_apart in Clear;unfold contained_word in Cell;lia.
- split.
+ destruct Layout as(w & row & L0 & _ & _ & _ & Loc & C & _).
destruct(live_cache_unique s ws item w row (proj1 Prefix)(proj1 C))as(-> & ->).
pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in Hp,H0;rewrite Hp in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame x t hp top ws item C0 (proj1 Span) _ Dom Byte _).
* apply Keys;cbn;tauto.
* intros base len a R W.
destruct(cache_regions_fit x hp ws item Low C0 base len R)as(_ & _ & End).
unfold contained_word in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc & Above & _).
destruct R as[(-> & ->)|Seg].
-- destruct(cache_slot_below_block s ws bs item (proj1 Prefix) Placed);lia.
-- destruct(Loc base len Seg)as[Before|High];[lia|].
assert(Off:segment_apart d size base len).
{ apply NNPP;intro Bad;apply(proj1(proj2 Packet) ev E).
exists ws,item,d,size,base,len;exact(conj(proj1 Prefix)(conj Alloc(conj Seg(conj Above(conj High Bad))))). }
unfold segment_apart in Off;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K))).
Qed.
End Qz2635.

Module Qz2636.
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
Import Qz220a Qz224d Qz2615 Qz2617 Qz2212 Qz2618 Qz21ad Qz2635 Qz182f Qz1f39 Qz101e Qz2f2 Qzd4 Qz3 Qz2b5 Qz1369 Qz3e4 Qzde Qz1376 Qz8b1 Qzd52 Qz1b3d Qz18 Qz649 Qz2ac Qz3d2 Qz31e Qz81 Qz1981 Qz1377 Qz5 Qz64c Qz1010 Qz149 Qzd3 Qz159 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_call_layout {F}(start s h x t:state 64 F) pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>destruct_layout_step s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->preserves_reservations s x bs tx msg fence first ->Q x ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Q t.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101e.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(packet_write_layout start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb (relocated_segment s ev) cursor top
Es After Layout Packet (layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Py Pt Al (conj More Cap) D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_n") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_cap") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ws") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (Pres owns Rt))Own).
- intros a Low Clear.
exact(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py Low)) Clear).
Qed.
End Qz2636.

Module Qz2637.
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
Import Qz1cfc Qz2636 Qz224a Qz2617 Qz2212 Qz2249 Qz24e2 Qz2217 Qz181e Qz21ad Qz24d7 Qz24d3 Qz24d5 Qz22eb Qz182f Qz2585 Qz1f39 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz1828 Qz5 Qz12ab Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_deletion_layout input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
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
exact(deletion_call_layout boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qz2637.

Module Qz2638.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2616 Qz2619 Qz261a Qz2618 Qz261b Qz22eb Qz1f39 Qz8b7 Qz3 Qz1899 Qz44f Qz1a9 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz5 Qz1010 Qz1e.
Import Qz262f Qz1f3a Qz181e.
Import Qz2617.
Import Qz2634 Qz21ad.
Import Qz2637.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_layout_preserved input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
head_orders msg tx s ->remaining_links s tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
Step t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(destruct_layout s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec
M (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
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
Qed.
End Sites.
End Qz2638.

Module Qz2639.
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
Import Qz1c09 Qz2616 Qz1f4b Qz21ab Qz21ad Qz2084 Qz1f47 Qz1f50 Qz1f1e Qz1f39 Qz8b7 Qz200f Qz1f4a Qz8b1 Qz2c Qz1828 Qz5 Qz159.
Import Qz2617.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

(* The log vector and deletion table may both grow during SELFDESTRUCT.
   Their old allocations need separation, but new ones are above every
   segment of the original cache and every row in the common list. *)
Lemma destruct_packet_join {F}(start s t:state 64 F) ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->active_child t ev ->heap_ptr_at s hp ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
reserved_log t bs tx msg fence first ev ->log_capacity_ok t ->
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old E Et Hp Origin Log Capacity Step.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old E)
as(ws & item & L & Placed & Gap & Common & Prefix).
destruct(Step ws item L Placed Gap Common Prefix)as(Preserved & Cached).
pose proof(proj2 Gap ev E)as Apart.
pose proof(proj1(proj2 Old))as Clear.
split;[split|split;[|exact Capacity]].
- intros e Ae;rewrite(Id e Ae);exact Log.
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Preserved _).
intros r I b len c k Alloc Seg.
destruct(Origin b len Alloc)as[Prev|Fresh];[exact(Apart r I b len c k Prev Seg)|].
destruct Common as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct Prefix as(_ & _ & _ & h & old & fresh & warm & Lay & _).
pose proof(proj1 Lay)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
right;refine(N.le_trans _ _ _ _ Fresh).
exact(ready_segments_below s hp r c k (proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))) Seg).
- intros e Ae (w & q & b & len & c & k & Cache & Alloc & Seg & Low & Above & Bad);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Cached) Cache)as(-> & ->).
destruct(Origin b len Alloc)as[Prev|Fresh].
+ apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj(proj1 Prefix)(conj Prev(conj Seg(conj Low(conj Above Bad))))).
+ destruct(proj1 Prefix)as(h & H & _ & _ & Ws & C0).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(cache_regions_fit s hp ws item Ws C0 c k (or_intror Seg))as(_ & _ & End).
apply Bad;right;lia.
Qed.
End Qz2639.

Module Qz263a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cfc Qz2616 Qz2638 Qz2639 Qz181e Qz21ad Qz2587 Qz2515 Qz256e Qz1f39 Qz8b7 Qzd4 Qz3 Qz44f Qz1a9 Qz8b1 Qz23 Qz1aac Qzd52 Qz18 Qz2c Qz2ac Qz5d5 Qz81 Qz1377 Qze3 Qze97 Qzf0d Qz5 Qz1e Qz159.
Import Qz2617.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Loss.
Context (s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb).

Definition destruct_headers ev (hp:word 64):Prop:=
(forall b len,relocated_segment t ev b len ->relocated_segment s ev b len \/w2n hp<=w2n b) /\
forall l data cap,gas_cell t ev 88=panSem.Word l ->gas_cell t l 0=panSem.Word data ->
gas_cell t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\gas_cell s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data /\2<=cap /\
exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns data (8*cap)).

Lemma headers_post start ev hp:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->active_child t ev ->heap_ptr_at s hp ->w2n msg+176<=w2n hp ->
pending_reservations s t bs pl rows n bo arr tx log builder msg fence first ->
destruct_headers ev hp ->Step ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old Act Et Hp Low Pres (Del & Vector) Keep.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old Act)
as(ws & item & L & Placed & Gap & Rows & Prefix).
destruct(Keep ws item L Placed Gap Rows Prefix)as(_ & _ & _ & _ & top & prev & fresh & warm & Lay & _).
assert(Tables:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)
by(exists top,prev,fresh,warm;exact Lay).
specialize(Pres Tables).
refine(destruct_packet_join start s t ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout Old Act Et Hp _ _ _ Keep).
- intros b len [D|(l & c & S0 & Data & Size & Small & Heap & Len)].
+ destruct(Del b len D);[left;now left|now right].
+ destruct(Vector l b c S0 Data Size Small)as[(A & B & C)|(Above & _)];[left;right;exists l,c;auto 8|now right].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A & B & C)|(Above & _ & Own)].
+ destruct(proj1(proj1 Old) ev Act l data cap A B C Small Heap)as(Floor & owns & T & O).
split;[exact Floor|exists owns;exact(conj(Pres owns T)O)].
+ split;[lia|exact Own].
- intros e E l data Slot Data Tiny.
assert(e=ev)by(unfold active_child in E,Et;rewrite Et in E;now injection E).
subst e;destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))
as[(A & B & C)|(_ & Impossible & _)];[exact(proj2(proj2 Old) ev Act l data A B C)|lia].
Qed.






End Loss.
End Qz263a.

Module Qz263b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1953 Qz20a8 Qz3ae Qz123d Qzd4 Qz3 Qz17c Qz1955 Qz1954 Qz318 Qz3e4 Qz4a Qzde Qz8b1 Qz18 Qz1350 Qz2ac Qz7c1 Qz1044 Qze1 Qz31e Qz81 Qz5 Qz1e Qz159 Qz4f.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

Lemma emitter_vector_origin input ctxt s0 k en t ev l hp top rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->heap_ptr_at t top ->
gas_cell en ev 88=panSem.Word l ->
owned_merge_log en ev (fun p=>p=(ev+n2w 88)%w) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
gas_cell t ev 88=panSem.Word l /\vector_origin en t l (w2n hp) top.
Proof.
intros D start M Enter Fr Ev H Hi Pt Slot Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- unfold gas_cell,vector_origin;unfold gas_cell;rewrite(f_equal fst Same:memory t=memory en).
split;[exact Slot|intros;now left].
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0077.Qz1955.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0077.Qz1955.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0077.Qz1955.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x ProofBatch0077.Qz1955.log_site ProofBatch0077.Qz1955.log_args p D(proj1 M)Enter High At(conj eq_refl eq_refl)). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct Layout as(q & data & n & cap & Pub & (Data & Len & Size) & Above & Gap & Rest).
rewrite Slot in Pub;injection Pub as <-.
assert(Sx:gas_cell x ev 88=panSem.Word l).
{ unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot. }
assert(Vx:vector_words x l data n cap).
{ unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0077.Qz1955.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0077.Qz1955.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).

set(y:=set_locals ls(dec_clock x)).
assert(Pz:heap_ptr_at z top)by(unfold heap_ptr_at in *;rewrite(f_equal snd Same:globals t=globals z)in Pt;exact Pt).
assert(Owned:owned_merge_log y ev (fun p=>p=(ev+n2w 88)%w)).
{ exists l,data,n,cap;exact(conj Sx(conj Vx(conj Above(conj Gap Rest)))). }
split.
+ unfold gas_cell;rewrite(f_equal fst Same:memory t=memory z).
rewrite(proj2(append_owned_log y z ev entry h v (fun p=>p=(ev+n2w 88)%w) Mx Fr Ptr (proj2 Bound)
ltac:(intros p Eq;right;rewrite Eq,Off;lia) eq_refl Owned Name Log Ex) _ eq_refl);exact Sx.
+ refine(vector_origin_frame en z t l (w2n hp) top top _ (N.le_refl _) _).
2:{ intros;unfold gas_cell;now rewrite(f_equal fst Same:memory t=memory z). }
refine(vector_origin_append en y z ev l (w2n hp) h top (fun _=>False) entry v
Mx Fr Name Log Sx (proj1 Bound) _ _ Pz Ex).
* exists data,n,cap;refine(conj Ptr(conj(proj2 Bound)(conj Vx _))).
destruct Rest as(Pos & Fit & End & _);repeat split;try assumption;contradiction.
* refine(vector_origin_frame en en y l (w2n hp) hp h (vector_origin_start _ _ _ _) (proj1 Bound) _).
intros i I;change(gas_cell x l i=gas_cell en l i);unfold gas_cell.
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);reflexivity.
Qed.
End Qz263b.

Module Qz263c.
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
Import Qz2207 Qz21fc Qz2632 Qz263b Qz241e Qz20b4 Qz182f Qz1f47 Qzd4 Qz3 Qz2b5 Qzde Qz1376 Qz8b1 Qzd52 Qz1321 Qz18 Qz1350 Qz2ac Qz1044 Qz81 Qze97 Qzf0d Qz5 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Definition vector_post {F}(s t:state 64 F) ev l (hp:word 64) bs tx msg fence first:Prop:=
gas_cell t ev 88=panSem.Word l /\
forall data cap,gas_cell t l 0=panSem.Word data ->gas_cell t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(gas_cell s l 0=panSem.Word data /\gas_cell s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data /\2<=cap /\
exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns data (8*cap)).

Lemma vector_post_keep {F}(s x t:state 64 F)ev l hp bs tx msg fence first:
vector_post s x ev l hp bs tx msg fence first ->log_header_frame x t ev ->
preserves_reservations x t bs tx msg fence first ->vector_post s t ev l hp bs tx msg fence first.
Proof.
intros (Slot & Post) (Pub & Head) Keep.
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Head l Slot)in Data,Size by(cbn;auto).
destruct(Post data cap Data Size Small)as[Prev|(Above & Big & owns & Rt & O)];[now left|right].
exact(conj Above(conj Big(ex_intro _ owns(conj(Keep owns Rt)O)))).
Qed.

Theorem emitter_vector_post input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log builder msg fence first cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->
Qz1f47.reserved_log s bs tx msg fence first ev ->
gas_cell s l 16<>panSem.Word(n2w 1) ->
preserves_reservations s x bs tx msg fence first ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x cursor ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
vector_post s t ev l cursor bs tx msg fence first.
Proof.
intros D start M Visit Fr E Ex Live Slot Head After Res Big Pres (hp & old & fresh & warm & Lay) Ptr Run.
assert(cursor=hp)by(unfold heap_ptr_at in Ptr;rewrite(proj1 Lay)in Ptr;now injection Ptr).
subst cursor.
pose proof Lay as(H & Align & Lim & BT & TF & FM & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(transfer_log_frontier x t _ hp ret (or_introl eq_refl) Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After Res Pres Lay Cell Run). }

pose proof(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K)))as Post.
destruct Head as(Pub & Fields).
assert(Owned:owned_merge_log x ev(fun p=>p=(ev+n2w 88)%w)).
{ destruct Live as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & Low & Gap & Pos & Fit & End & Clear) & _).
rewrite Slot in S;injection S as <-.
exists l,data,count,cap;split;[exact(eq_trans Pub Slot)|].
split;[unfold vector_words;repeat split;rewrite(Fields l Slot)by(cbn;auto);assumption|].
refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p Eq;apply Clear;now left. }
destruct(emitter_vector_origin input ctxt s0 k x t ev l hp top ret D M Visit Fr Ex H Lim Pt (eq_trans Pub Slot) Owned Run)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[(D0 & C0)|(Floor & End & Wide & BigCap)].
- left;rewrite(Fields l Slot)in D0,C0 by(cbn;auto);auto.
- right;split;[exact Floor|split;[exact Wide|]].
destruct BigCap as[Large|Tiny];[|rewrite(Fields l Slot)in Tiny by(cbn;auto);contradiction].
exact(proj2(reserve_after_layout x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data (8*cap)
Lay Post Floor ltac:(lia) End)).
Qed.
End Qz263c.

Module Qz263d.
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
Import Qz1cfc Qz2212 Qz263a Qz2249 Qz24e2 Qz263c Qz2217 Qz21ad Qz24d3 Qz22eb Qz182f Qz1f39 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz1377 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_vector input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz81.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s hp ->vector_post s z ev l hp bs tx msg fence first.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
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

destruct(Prefix _ (or_introl(or_introl eq_refl)))as(Tables & Cov & _).
destruct(Cov hp Hp)as(cursor & Ptr & Grow & _).
assert(Big:gas_cell s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & _) & _).
rewrite Slot in S;injection S as <-;exact(proj2(proj2 Good) ev Ev l data Slot V0). }
destruct(emitter_vector_post input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After
(proj1(proj1 Good)ev Ev) Big
(fun owns Rt=>preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt)))
(proj1(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
Ptr Call)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above & Rest)];[now left|right;split;[lia|exact Rest]].
Qed.

Lemma headers_from_vector s t ev l hp bs tx msg fence first:
gas_cell s ev 88=panSem.Word l ->
(forall b len,relocated_segment t ev b len ->relocated_segment s ev b len \/w2n hp<=w2n b) ->
vector_post s t ev l hp bs tx msg fence first ->
destruct_headers s t bs tx msg fence first ev hp.
Proof.
intros Slot Back (End & Post);split;[exact Back|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as <-.
destruct(Post data cap Data Size Small)as[Old|New];[left;auto|now right].
Qed.
End Qz263d.

Module Qz263e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz263d Qz263a Qz263c Qz2217 Qz182f Qzd4 Qz4a Qz1376 Qz2c Qz1377 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Headers.
Context (s:S)(ev l hp bs tx msg fence first:word 64).
Definition header_post (x:S):Prop:=
gas_cell x ev 136=gas_cell s ev 136 /\
(forall b len,relocated_segment x ev b len ->relocated_segment s ev b len \/w2n hp<=w2n b) /\
vector_post s x ev l hp bs tx msg fence first.

Lemma header_post_initial:gas_cell s ev 88=panSem.Word l ->header_post s.
Proof.
intros Slot;split;[reflexivity|split;[auto|]].
split;[exact Slot|intros;now left].
Qed.

Lemma header_post_result x:gas_cell s ev 88=panSem.Word l ->header_post x ->
destruct_headers s x bs tx msg fence first ev hp.
Proof. intros Slot (_ & Back & Post);exact(headers_from_vector s x ev l hp bs tx msg fence first Slot Back Post). Qed.

Lemma header_post_frame x y rec:
full_packet s ev rec ->header_post x ->
(forall p,prefix_watch ev rec l p ->memory y p=memory x p) ->
preserves_reservations x y bs tx msg fence first ->header_post y.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & _ & Rec & _) (Slot & Back & Post) Keep Own.
assert(Pub:gas_cell y ev 136=gas_cell x ev 136)by(apply Keep;right;now left).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(vector_post_keep s x y ev l hp bs tx msg fence first Post _ Own).
apply(watch_header x y ev l(proj1 Post));intros p I;apply Keep;now left. }
intros b len (d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite Pub,Slot,Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i).
{ intros i Small;apply Keep;right;right;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End Qz263e.

Module Qz263f.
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
Import Qz220a Qz224d Qz2614 Qz2615 Qz263d Qz2212 Qz263a Qz263c Qz182f Qz2585 Qz1787 Qz101e Qz2f2 Qzd4 Qz3 Qz1369 Qz3e4 Qzde Qz1376 Qz8b1 Qz1b3d Qz1983 Qz18 Qz649 Qz2ac Qz3d2 Qz31e Qz81 Qz1981 Qz1784 Qz5 Qz64c Qz1010 Qz149 Qzd3 Qz159 Qz173.
Import Qz263e Qz2586 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_vector_headers (s h x t:state 64 HostMemory.HostMemory) l ev rec tail bs tx msg fence first hp site args body ls rt ret:
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
gas_cell s ev 88=Word l ->preserves_reservations s x bs tx msg fence first ->
vector_post s x ev l hp bs tx msg fence first ->
header_post s ev l hp bs tx msg fence first t.
Proof.
intros M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run SlotL Pres Old.
destruct(deletion_call_headers s h x t ev rec tx msg hp site args body ls rt ret
M Ev Fr H Packet Step Dom Keep Heap At Here En Run)as(Header & Back).
split.
{ destruct(deletion_call_reserved s h x t ev rec tail bs tx msg fence first hp site args body ls rt ret
M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run)as(_ & Words).
destruct Packet as(tab & keys & nodes & ord & cap & size & stride & Pub & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 136)%w=w2n ev+136)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
unfold gas_cell;rewrite Words by (rewrite Off;change(scratchStart<=w2n ev)in Pf;lia).
exact(Keep tab Pub _ (or_intror(or_introl eq_refl))). }
split;[exact Back|refine(vector_post_keep s x t ev l hp bs tx msg fence first Old Header _)].
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _).
destruct En as(vs & Args & Look & Tick).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101e.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(block_set_names y t ret My Run)as Keys.
intros owns Rt.
pose proof(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns Rt)as Tables.
refine(reserved_tables_across_layout_frame y t bs tx msg fence first cursor top owns Tables Py Pt Al (conj More Cap)
(Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) D Byte _).
intros old fresh warm Bl Tr W G a A0.
assert(Fz:frozen_lookup y cursor bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(frozen_lookup_below y cursor bs tx msg fence first owns Tables Py a Fz)as Bound.
refine(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py Bound)) _).
intros base len Seg;destruct Res as(more & R0 & Reg).
destruct(Reg ev rec (or_introl eq_refl)base len Seg)as(Own & Above).
exact(saved_frozen_apart s y bs tx msg fence first cursor owns more base len a
(preserve_reservations_trans s x y _ _ _ _ _ Pres (preserve_reservations_frame x y _ _ _ _ _ eq_refl))
R0 Own Above Fz).
Qed.
End Qz263f.

Module Qz2640.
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
Import Qz1cfc Qz224a Qz263f Qz263d Qz2212 Qz263a Qz2207 Qz2249 Qz24e2 Qz263c Qz2217 Qz181e Qz21ad Qz24d7 Qz24d3 Qz24d5 Qz22eb Qz182f Qz2585 Qz1f39 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qze3 Qz1828 Qz5 Qz12ab Qz1010 Qz1e Qz159.
Import Qz263e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_deletion_headers input ctxt initial k address lo kb cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s cursor ->header_post s ev l cursor bs tx msg fence first z.
Proof.
intros D boot main builder Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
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

assert(cursor=hp)by(unfold heap_ptr_at in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(deletion_vector_headers s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call Slot Prev _).
refine(before_deletion h x site args (fun u=>vector_post s u ev l hp bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(vector_post_keep s u w ev l hp bs tx msg fence first Pre _ _).
+ unfold log_header_frame,gas_cell;rewrite(f_equal fst Data:memory w=memory u);auto.
+ intros owns Rt;refine(runtime_tables_heap_frame u w bs tx msg fence first owns Rt Dm By _ _).
* intros name _;now rewrite(f_equal snd Data:globals w=globals u).
* intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(watch_header s mid ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as(Pub & Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(destruct_emit_vector input ctxt initial k address lo kb hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ A) C Ent)as Into.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End Qz2640.

Module Qz2641.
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
Import Qz1cfc Qz2215 Qz2218 Qz263d Qz2206 Qz2249 Qz263e Qz2217 Qz21ad Qz24d3 Qz24d5 Qz22eb Qz1f39 Qz8b7 Qzd4 Qz3 Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qzd52 Qz18 Qzdf7 Qz1374 Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_headers input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz81.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s hp ->header_post s ev l hp bs tx msg fence first z.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(emit_site_branch h x site args At Here)as Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(hp=top)by(unfold heap_ptr_at in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet (proj1(proj1 Good)ev Ev) Hp Hi ltac:(lia) ltac:(lia))as Seed.
assert(Pre:deletion_prefix s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _ (or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(deletion_cell_location s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base & len & Seg & Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(readable_relocated_branch input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(deletion_emit_call input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Hp ltac:(lia) ltac:(lia) Packet Seed Header
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call Pre)as(_ & _ & Keep).
split;[|split].
- destruct Packet as(tab & keys & nodes & ord & max & size & stride & Pub & _).
exact(Keep tab Pub _ (or_intror(or_introl eq_refl))).
- intros base len (d & keys & nodes & ord & c & S0 & K & N & O & C & Rest).
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & _ & (_ & _ & _ & _ & Roof) & _).
assert(Sz:gas_cell z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _ (or_intror(or_introl eq_refl))) Pub).
rewrite Sz in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell z tab i=gas_cell s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(destruct_emit_vector input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End Qz2641.

Module Qz2642.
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
Import Qz1c5b Qz1cfc Qz221f Qz24d1 Qz24c5 Qz24c9 Qz226b Qz2217 Qz2244 Qz24d2 Qz22eb Qz226a Qz182f Qz105f Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz1ebf Qz12bc Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_prefix_watch input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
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
List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,prefix_watch ev rec l p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(header_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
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
Qed.
End Qz2642.

Module Qz2643.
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
Import Qz1c5b Qz1cfc Qz221f Qz2642 Qz24d1 Qz24c9 Qz263e Qz2244 Qz22eb Qz226f Qz220e Qz2270 Qz105f Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz1376 Qz1ebf Qz12bc Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_prefix_headers input ctxt initial k main start hp (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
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
List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
header_post o ev l hp bs tx msg fence first x ->header_post o ev l hp bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound Old.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
assert(Packet:full_packet o ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 Bo)))))).
refine(header_post_frame o ev l hp bs tx msg fence first x z rec Packet Old _ _).
{ exact(destruct_prefix_watch input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound). }
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
3:{ destruct(readable_getter_sites input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(Pass & _).
intros owns Rt;exact(Pass owns Rt). }
all:enough(Rel:relocation_step x z bs tx msg fence first)by
(intros owns Rt;exact(proj1(Rel owns Rt))).
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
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
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty)).
+ destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(proj2 Cov).
Qed.
End Qz2643.

Module Qz2644.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz1a8 Qz2212 Qz1cfe Qz2273 Qz2143 Qz105f Qz3 Qz3e4 Qzde Qz50 Qz2c8 Qz473 Qz1b3d Qz1715 Qz18 Qz186f Qz2ac Qz123e Qz31e Qz81 Qz54 Qz55 Qz491 Qz1483 Qz5 Qz1010 Qz173.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_header_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->
(forall a,sstore_word ev a ->w2n a+8<=w2n ev+240 ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h P destruct_leaf destruct_calls M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx);[|intros;now rewrite(f_equal fst Eq:memory y=memory x)].
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(destruct_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)_ Px).
intros a Slots MaskRange.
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
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))_ Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ refine(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)_ Px).
intros a Slots _;exact(sstore_frame_word x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow a Slots).
+ apply bool_decide_spec in Mask;subst f.
refine(Move x z Mx(binding_heap x ev (strlit "to_address_masked") args 0 body ls rt o z eq_refl Mx Fr (Active site x L) En Body Flow)_ Px).
intros a Slots MaskRange.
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
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz2644.

Module Qz2645.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz263c Qz263e Qz2217 Qz182f Qz2273 Qzd4 Qz3c9 Qz4a Qzde Qz1376 Qz2c Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Headers.
Context (s:S)(ev l hp bs tx msg fence first:word 64).

Lemma header_move x y rec:
frame_record ev ->gas_cell s ev 88=panSem.Word l ->
full_packet s ev rec ->header_post s ev l hp bs tx msg fence first x ->
(forall p,sstore_word ev p ->w2n p+8<=w2n ev+240 ->handler_outside ev rec p ->memory y p=memory x p) ->
preserves_reservations x y bs tx msg fence first ->header_post s ev l hp bs tx msg fence first y.
Proof.
intros (_ & Roof & _) Read (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (l0 & data & n0 & count & Read0 & _ & High & Gap & _) & Rec & Head & _) (Slot & Back & Post) Keep Own.
rewrite Read in Read0;injection Read0 as <-;specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;[|lia|split;[|intro E;apply(f_equal w2n)in E;lia]];
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:gas_cell y ev 136=gas_cell x ev 136)by(apply Kp;rewrite Off by lia;lia).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(vector_post_keep s x y ev l hp bs tx msg fence first Post _ Own).
apply(watch_header x y ev l(proj1 Post));intros p [->|(i & I & ->)];apply Kp.
- rewrite Off by lia;lia.
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros b len (d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite Pub,Slot,Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i).
{ intros i Small;apply Kp;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End Qz2645.

Module Qz2646.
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
Import Qz2212 Qz2644 Qz2645 Qz263e Qz182f Qzd4 Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3e4 Qz1a9 Qz2c2 Qzde Qz1376 Qz8b1 Qz473 Qz18 Qz2c Qz2ac Qz10 Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz1576 Qz165f Qz1828 Qz5 Qz1c5c Qz1c5d Qz1010 Qzc Qze63.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Context (s:S)(ev rec l hp bs tx msg fence first:word 64).
Local Abbreviation Step:=(header_post s ev l hp bs tx msg fence first).

Theorem header_dispatch main (start t:S) lower:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
gas_cell s ev 88=panSem.Word l ->full_packet s ev rec ->
lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Slot Packet Time Writers Call.
assert(Same:forall x y,state_frame y=state_frame x ->Step x ->Step y).
{ intros x y Eq Pre;refine(header_move s ev l hp bs tx msg fence first x y rec Fe Slot Packet Pre _
(preserve_reservations_frame x y _ _ _ _ _ Eq));intros;now rewrite(f_equal (@memory 64 _) Eq:memory y=memory x). }
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_header_flow h y ev Step r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _ (G & D & B & W) H Pre.
refine(header_move s ev l hp bs tx msg fence first x z rec Fe Slot Packet Pre _ _).
+ intros p I J _;exact(H p I J).
+ intros owns Rt;exact(runtime_tables_heap_frame x z bs tx msg fence first owns Rt D B (fun key _=>f_equal (fun gs=>FLOOKUP gs key) G) W).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(Same s h Eq(header_post_initial s ev l hp bs tx msg fence first Slot)). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
set(Q:=fun y:S=>Step y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(Same x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code s);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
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
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(Same z (set_locals(locals s)z) eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).

apply(Same last t Fin).
refine(header_move s ev l hp bs tx msg fence first z last rec Fe Slot Packet Qz _ _).
+ destruct(exception_frame_keys entry last ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(_ & Foot).
intros p _ _ Hand;exact(Foot p Hand).
+ intros owns Rt;refine(runtime_tables_heap_frame z last bs tx msg fence first owns Rt Dom Be Keys _).
intros p H0;apply Words;lia.
Qed.
End Dispatch.
End Qz2646.

Module Qz2647.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cfc Qz2640 Qz2641 Qz2638 Qz263a Qz2643 Qz2646 Qz263e Qz181e Qz21ad Qz2587 Qz2515 Qz1f39 Qz1f3a Qz8b7 Qz3 Qz1899 Qz44f Qz1a9 Qz23 Qz1aac Qzd52 Qz18 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Loss.
Context (s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem destruct_packet_closed input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
forall root stack ev rec tail l aa ak,
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->
~log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo ->
False.
Proof.
intros D start main Root Site U P Time Floor Orders Before After Old Layout
root stack ev rec tail l aa ak B Fetch Call Saved Bad.
pose proof(proj1(proj1 Old))as Res.
pose proof Saved as(Loc & Marks & _).
pose proof B as(_ & _ & ((Ev & _) & L) & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(readable_destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & SavedCells).
pose proof(destruct_layout_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Old Layout
B (Loc ev Ev) Order Fetch Call)as Keep.

apply Bad;refine(headers_post s t bs pl rows n bo arr tx log buf address msg fence first lo kb start ev hp Layout Old Ev Et Hp ltac:(lia) Pres _ Keep).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2 B)))as(St & (Packet & _) & _ & Slot).
refine(header_post_result s ev l hp bs tx msg fence first t Slot _).
refine(header_dispatch s ev rec l hp bs tx msg fence first main sys t lower
Ms (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
change(List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(destruct_prefix_headers input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(destruct_emit_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Old Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(destruct_deletion_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Old Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
End Loss.
End Qz2647.

Module Qz2648.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz25e8 Qz238a Qz2375 Qz2376 Qz21ad Qz252a Qz251a Qz2515 Qz2234 Qz1f39 Qz1649 Qz1c22 Qz1c1f Qz189f Qz1a9 Qz1b3 Qz2c2 Qz8b1 Qzd52 Qz1c1d Qze0 Qz18 Qz1374 Qz2ac Qz81 Qz54 Qz1981 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

(* The allocation prefix preserves the log packet even on an EVM exception.
   If a loss did occur, execution must have reached the sender getter. *)
Lemma creation_packet_sender (s d h t y:S) second r start kb root stack parent cont tail l:
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
reached frame_dispatch_call d(creation_body second)h ->state_frame h=state_frame s ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call End Before After Nest X Chain Layout Old Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->
state_frame t=state_frame pre ->
readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back (ev & rec & _ & _ & Stack & _ & _ & _ & Ok & _).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold active_child in Act,Parent;rewrite Parent in Act;injection Act as <-.
destruct End as[(v & V & _)|(exn & z & u & _ & Ez & Err & Catch & Ey)];[congruence|].
assert(Mp:mapped pre)by(change(mapped(state_frame pre));rewrite <-Back;exact(mapped_preserved _ _ _ _ Call M)).
apply Lost.
exact(protected_log_step s pre parent bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack cont tail l kb Before After Nest X Chain Layout Old
(caught_packet_tail s pre y z u parent bs pl rows n bo arr tx log buf address msg fence first lo exn
Before After Mp (eq_trans Ez Back) Err Catch Ey) Ok). }
assert(Result:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(creation_run h t second r M Result Call)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path & Entry & Site & Out)].
{ destruct Result as[(v & V)|(e & E)].
- subst r.
assert(Cut:prefix_target create_mark [] (creation_body second)=Some(creation_binding second))
by(destruct second;[exact create2_cut|exact create_cut]).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u & last & Path & _).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Z & _).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl (Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail0 & root0 & stack0 & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Failed)|Run].
- exfalso;refine(Fail pre ex _ (eq_trans (Throw ex Failed)(eq_trans Back(eq_sym Eq))) Setup).
destruct Out as[(e & E0 & Run0 & _)|(v & w & Run0 & _)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold active_child in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.


End Loss.
End Qz2648.

Module Qz2649.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2376 Qz229a Qz242e Qz242c Qz242b Qz21b0 Qz2533 Qz2536 Qz2534 Qz2515 Qz182f Qz21b7 Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz1 Qz44f Qz1a9 Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz54 Qz55 Qz5 Qz670 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_loss_guard (y:S) input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
packet_loss_shape y ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
exists en ca z last o m,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
(exists x,r=Some(Exception(strlit "EvmErr")x) /\state_frame t=state_frame z /\readable_launcher bs tx msg fence first t).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss Shape End.
destruct(readable_creation_dispatch_start s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & Init & Loc & Keys & Cm & Kind & Addr & Args & Ptr & Low & High &
Keep & Target & Reach & Tb & K & Preserve & Msg & Back & [Thrown|
(v & depth & w & ev & rec & sp & R & _ & _ & _ & _ & _ & _ &
open_en & opened & child & cr & entry & final & out &
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Safe) & _)]).
- exists en,ca,z,last,o,m;repeat first [assumption|split].
- destruct End as[(val & _ & Same)|(ex & E)];[|congruence].
exfalso;exact(Safe(packet_loss_data y t (f_equal (@memory_globals _) Same) Shape)).
Qed.
End Entry.
End Qz2649.

Module Qz264a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz21bf Qz23f4 Qz238f Qz2376 Qz21c0 Qz222a Qze68 Qz1c1f Qz1b4b Qz477 Qz18 Qze6a Qz54 Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma packet_reject_frame (s t:S) ev:
state_frame t=state_frame s ->rejection_tail s t ev.
Proof.
intros E orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_frame orig s t _ _ _ _ _ _ _ _ E W)(refund_same s t E)).
Qed.

Lemma packet_reject_join (s t u:S) ev:
rejection_tail s t ev ->rejection_tail t u ev ->rejection_tail s u ev.
Proof.
intros A B orig bs tx msg fence first rec a Fr Gap Cls Away W.
destruct(A orig bs tx msg fence first rec a Fr Gap Cls Away W)as(Wt & Path).
destruct(B orig bs tx msg fence first rec a Fr Gap Cls Away Wt)as(Wu & Rest).
exact(conj Wu(refund_trans _ _ _ Path Rest)).
Qed.

Lemma packet_reject_stack (s t:S) ev stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->rejection_tail s t ev.
Proof.
intros Check M Run Flow orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_stack stmt orig s t ev rec fuel r bs tx msg fence first a Check M Fr Gap Cls Run Flow W)
(refund_stack _ s t ev rec fuel _ Check M Fr (proj1(proj1(proj2 W))) Run Flow)).
Qed.

Lemma insufficient_packet (s t:S) ev r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->rejection_tail s t ev \/creation_warming s t r.
Proof.
intros M Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs s);exact M).
assert(Check:checked_effects(effect_function stack_effect 1)gc_rej1=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
exact(packet_reject_join s u t ev(packet_reject_frame _ _ _ Eq)
(packet_reject_join u last t ev(packet_reject_stack _ _ ev _ 1 _ Check Mu Rej Fl)
(packet_reject_frame _ _ _ Exit))).
Qed.

Lemma creation_packet_exit (u en mid t post last:S) ev r:
mapped en ->launch_flow r ->
creation_outcome u en mid t r ->state_frame mid=state_frame last ->
rejection_tail post last ev ->rejection_tail post t ev.
Proof.
intros M Flow [(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)] E A.
- exact(packet_reject_join post last t ev A(packet_reject_frame _ _ _ (eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Run M).
exact(packet_reject_join post last t ev A(packet_reject_join last v t ev(packet_reject_frame last v ev E)
(packet_reject_join v w t ev(packet_reject_stack _ _ ev _ 1 _ started_tail_checked Mv Tail Flow)
(packet_reject_frame _ _ _ Exit)))).
Qed.
End Qz264a.

Module Qz264b.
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
Import Qz23fa Qz2405 Qz2408 Qz2406 Qz238f Qz264a Qz2407 Qz2243 Qz21c0 Qz222a Qz8b7 Qzd4 Qz1 Qzde Qz1b44 Qzd52 Qz18 Qz2ac Qz81 Qze3 Qz5.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).





End Loss.
End Qz264b.

Module Qz264c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c6 Qz21be Qz2426 Qz264a Qz2421 Qz1cfe Qz21c0 Qz222a Qzd4 Qz1ca Qz51 Qz50 Qz2c8 Qz8c Qz1b47 Qz18 Qze89 Qze67 Qz48c Qz5 Qz1b4e Qz68.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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


Lemma collision_packet_store (s t:S) ev:
evaluate(refund_slot 184 "create_gas",s)=(None,t) ->rejection_tail s t ev.
Proof.
intros Run orig bs tx msg fence first rec a Fr Gap Cls Away (R & X & Apart & Old).
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
pose proof Run as E;unfold refund_slot in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s (Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word [184] (gas_addr(strlit "ev")184)
(Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]) s ev ptr v eq_refl Ev A V)
as(i & scalar & [<-|[]] & -> & ->).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)))as Keep.

pose proof(collision_store s t ev rec Fr Gap X Run)as((Live & _) & _).
assert(Heap:operand_heap s t).
{ refine(conj Gl(conj D(conj B _)));intros q Low;apply Keep.
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]. }
refine(conj(conj(regions_operand orig s t _ _ _ _ _ Heap R)(conj Live (conj _ _)))(refund_memory s t Heap)).
- intros b c L8 L232;unfold gas_cell in L8,L232.
rewrite Keep in L8,L232 by(intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia).
exact(Apart b c L8 L232).
- rewrite Keep;[exact Old|apply(proj2(proj1 Cls));cbn;auto 8].
Qed.

Theorem collision_packet (s t:S) ev r:
mapped s ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->rejection_tail s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(refund_slot 184 "create_gas",s)=(None,u) /\
evaluate(refund_if_charged,u)=(None,v) /\evaluate(reject_push_tail,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(returning_sequence (refund_slot 184 "create_gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(quiet_before_throw (refund_slot 184 "create_gas") _ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw _ _ u t ex(proj1(mapped_preserved _ _ _ _ A M)) credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(mapped_preserved _ _ _ _ A M)as Mu.

refine(packet_reject_join s u t ev(collision_packet_store _ _ ev A)(packet_reject_join u v t ev _ _)).
- intros orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(watch_optional orig u bs tx msg fence first ev rec a Fr Gap Away u v Mu
(conj W(refund_same u u eq_refl)) B).
- refine(packet_reject_stack v t ev _ 2 _ reject_push_effect(mapped_preserved _ _ _ _ B Mu) C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qz264c.

Module Qz264d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz25e8 Qz21bf Qz238e Qz238d Qz229a Qz264a Qz21ad Qz2244 Qz2243 Qz2362 Qz22eb Qz2234 Qz21c0 Qz222a Qz240b Qz1f39 Qz8b7 Qz3 Qz1 Qz1c1f Qz3c9 Qz188a Qz189f Qz44f Qz1a9 Qzde Qz8b1 Qz1b44 Qzd52 Qz12bc Qz1aff Qz18 Qzdf7 Qz1374 Qze67 Qz5d5 Qz81 Qz54 Qz1981 Qze3 Qz1828 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Theorem creation_post_watch input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1e.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
Qz3c9.handler_outside ev rec q ->cellP s ev rec q(memory s q) ->
Live ev rec q post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post
(Watch & _) q Cls Away Hand Cell.
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).

pose proof(Watch rec q Fr Gap Cls Hand Cell)as W.
destruct Frame as(G & Dom & Byte & Words).
assert(Wxq:copy_watch s x bs tx msg fence first ev rec q).
{ refine(proj1(watch_refund s pre bs tx msg fence first ev rec q Fr Gap Away pre x G Dom Byte _
(conj W(refund_same pre pre eq_refl)))).
intros b Free;apply Words;intros i I;apply Free;cbn[refund_frame_fields List.In]in *;tauto. }
destruct Lx as((_ & Rest) & X).
assert(Cx:Live ev rec q x)by exact(conj(conj Wxq Rest)X).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q x g
Fr Gap Cls Before After eq_refl eq_refl eq_refl Cx)as Le.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
refine(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q z post
Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
destruct Mode as[Mode|Mode].
{ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(paid_getter input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr KeyArg Le Run). }
assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros loc B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Run)as(_ & Lz & High).
exact Lz.
Qed.

Lemma creation_rejected_log start kb root stack ev rec tail l (post t y:S) (r:option(result 64)):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
handler_outside ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post) ->
rejection_tail post t ev ->mapped t ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Layout Old LivePost Reject M End.
refine(protected_log_step s s ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After N X C Layout Old _ _).
2:{ split;[|split;auto].
intros a q Fr Gap Cls Hand Cell;split;[intros owns R;exists owns;auto|exact Cell]. }
intros other q Fr Gap Cls Away Hand (_ & Cell).
pose proof(proj1(proj2(proj1(proj1 X))))as Cur.
pose proof(proj1(proj2(proj1(proj1 Cell))))as Cur'.
rewrite Cur in Cur';injection Cur' as <-.
destruct(LivePost q Cls Away Hand Cell)as((Watch & ((Rows & Cache) & _) & _) & _).
assert(Tail:packet_tail_ok s post ev bs pl rows n bo arr tx log buf address msg fence first lo y).
{ destruct End as[(v & _ & Y)|(ex & z & u & _ & Z & Err & Catch & Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(packet_reject_join post t y ev Reject(packet_reject_frame t y ev Y) s bs tx msg fence first cont a
Fr0 Gap0 Cls0 Away0 W)as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+ intro L;exact(refund_rows post y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+ intros ws item key;exact(refund_cache post y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(after_refund_packet s post t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject
(caught_packet_tail s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
destruct(Tail rec q Fr Gap Cls Away Hand Watch)as(Reg & Eq & Act & R & K).
exact(conj Reg(conj Eq(conj Act(conj(fun L H=>R L(Rows L H))(fun w i k H=>K w i k(Cache w i k H)))))).
Qed.

Definition creation_watched ev rec (post:S):Prop:=
forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
handler_outside ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post.

Definition creation_refunds_safe (t:S):Prop:=
forall ev rec post,executing_stack_state s ev rec ->creation_watched ev rec post ->rejection_tail post t ev ->False.

Lemma creation_refunds_at start kb root stack parent cont tail l (t y:S) (r:option(result 64)):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
mapped t ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
creation_refunds_safe t.
Proof.
intros Before After N X C Layout Old Bad M End ev rec post St Watch Refund.
pose proof(proj1 St)as(E & R & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
exact(Bad(creation_rejected_log start kb root stack ev rec tail l post t y r Before After N X C Layout Old Watch Refund M End)).
Qed.
End Loss.
End Qz264d.

Module Qz264e.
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
Import Qz2406 Qz264d Qz2243 Qz251a Qz2515 Qz2531 Qz22eb Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz188a Qz44f Qz4a Qzde Qz1b44 Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz54 Qzf0d Qz5 Qz1e Qz68.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).


Lemma creation_watch_high (post v:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->
Live ev rec (ev+n2w 112)%w v ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->Watch ev rec v.
Proof.
intros Fr Gap Old (((Reg & St & _) & Rest) & Data) Keep q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_ & _ & Apart & Eq) & _) & _).
refine(conj(conj (conj Reg(conj St(conj _ _))) Rest)Data).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.

Lemma creation_watch_gas (post v:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->
Live ev rec (ev+n2w 112)%w v ->
gas_step post v ev ->Watch ev rec v.
Proof.
intros Fr Gap Old (((Reg & St & _) & Rest) & Data) (_ & _ & _ & Keep) q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_ & _ & Apart & Eq) & _) & _).
refine(conj(conj (conj Reg(conj St(conj _ _))) Rest)Data).
- intros b c L8 L232;apply(Apart b c);unfold gas_cell in *;
rewrite <-Keep;try assumption;intros i I E;apply Qz68.offset_equal in E;
change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
- rewrite Keep;[exact Eq|intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto].
Qed.

Theorem creation_watched_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1e.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Watch ev rec x ->Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Watch ev rec u /\Live ev rec a u /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode Old L Own Run.
destruct(readable_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x t rv addr ca
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L Own Run)
as(u & last & v & Reach & A & Key & Lu & Held & High & Commit & Exit).
exists u,last,v.
refine(conj Reach(conj A(conj Key(conj _ (conj Lu(conj Held(conj High(conj Commit Exit)))))))).
exact(creation_watch_high x u ev rec Fr Gap Old Lu High).
Qed.
End Loss.
End Qz264e.

Module Qz264f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz21bc Qz2377 Qz21bf Qz237e Qz2244 Qz2243 Qz2362 Qz21bb Qz2517 Qz2522 Qz22eb Qz2351 Qz240b Qz2240 Qz2238 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1 Qz1197 Qz44f Qz4a Qzde Qz1c59 Qzfc Qz8b1 Qz480 Qz23 Qzd52 Qz12bc Qz1aff Qzf45 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz173 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Section Slot.
Context (off:N)(Small:off<=232).
Theorem getter_slot input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev off=gas_cell en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
destruct(account_region_frame input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T (proj1 Cell) RM Sponge target Kp Kb Addr)as(R & High).
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem optional_slot input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev off=gas_cell en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem alive_slot input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev off=gas_cell en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(optional_slot input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as(Mid & Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ transitivity(gas_cell y ev off);[exact(f_equal (fun m=>m (ev+n2w off)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold gas_cell.
transitivity(memory y (rec+n2w i)%w);[exact(f_equal (fun m=>m (rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem paid_account_slot input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\gas_cell z ev off=gas_cell x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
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
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(getter_slot input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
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
split.
+ exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(alive_slot input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Slot.
End Qz264f.

Module Qz2650.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz238e Qz2406 Qz238d Qz229a Qz235a Qz2244 Qz2243 Qz2362 Qz22eb Qz240b Qz264f Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qz4a Qzde Qzd52 Qz12bc Qzdf7 Qze67 Qz5d5 Qz81 Qz54 Qze3 Qz1828 Qz5 Qz1e Qz68.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem post_getter_room input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1e.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
forall i,i=16 \/i=232 ->gas_cell post ev i=gas_cell pre ev i.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
intros i J;unfold gas_cell;transitivity(memory x (ev+n2w i)%w).
2:{ apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia. }
change(gas_cell z ev i=gas_cell g ev i).
destruct Mode as[Mode|Mode].
{
assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
exact(proj2(getter_slot i ltac:(lia) input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run)). }
assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros j I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Run)as(_ & Lz & High).
apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma gas_room_positions (post v t:S) ev (rec:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell t ev i=gas_cell post ev i).
Proof.
intros(_ & End & _) Gap High (_ & _ & _ & Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+ apply High;lia.
+ intros j J Eq;subst q;cbn in J;rewrite frame_slot_offset in I by lia;lia.
- intros i I;unfold gas_cell;rewrite Keep.
+ apply High;rewrite frame_slot_offset by lia;lia.
+ intros j J Eq;apply Qz68.offset_equal in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

End Loss.
End Qz2650.

Module Qz2651.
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
Import Qz2420 Qz21bf Qz23fa Qz2405 Qz2408 Qz2406 Qz238f Qz2299 Qz264d Qz264a Qz264e Qz240c Qz2414 Qz240d Qz2407 Qz235a Qz2421 Qz2243 Qz2362 Qz22eb Qz21c0 Qz222a Qz2418 Qz1f39 Qz241b Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qz1b44 Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1e Qz68.
Import Qz2650.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition watched_deploy_run (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
Watched ev rec v /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem watched_deploy post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Watched ev rec post ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\reached after_sender post after_alive v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\rejection_tail v last ev) \/
watched_deploy_run post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old (v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Rec(conj Fields(conj At(conj High _))))).
refine(packet_reject_join v final last ev _ (packet_reject_frame _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(watch_refund orig v b t m f i ev cont a Frame Space Away v final G D B _
(conj Watch(refund_same v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_room_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap
(creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High) Lu Move).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
Definition watched_checked_run (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\
Watched ev rec x /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem watched_checks input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
watched_deploy_run post last ev rec ca o ->
watched_checked_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Watch & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_room_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj (creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo w x ev rec Fr Gap Watch Lx Keep)(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition watched_collision_run (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\
Watched ev rec z /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem watched_collision input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
watched_checked_run post last ev rec ca o ->
watched_collision_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Watch & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_room_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj (creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec Fr Gap Watch Lz Keep)(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
Definition watched_readable_nonce_entry (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\
Watched ev rec en /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem watched_nonce (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
watched_collision_run post last ev rec ca o ->
watched_readable_nonce_entry post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Watch & Rec & Fields & (owns & R & Own) & Run & End).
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
destruct(gas_room_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj (creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo p en ev rec Fr Gap Watch Le G)(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz2651.

Module Qz2652.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21de Qz2373 Qz238f Qz264d Qz2651 Qz264e Qz24c5 Qz2421 Qz2243 Qz2531 Qz2532 Qz22eb Qz182f Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



(* Name the actual commit and its return so a later heap preservation proof
   can be applied to this same execution. *)
Definition watched_commit (post u after:S) ev rec addr:Prop:=
creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec u /\
reached after_sender post (function_body guestFn_modify_state_commit)u /\
has_word u(strlit "addr")addr /\readable_key bs tx msg fence first u addr /\
exists v t,evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) /\
state_frame after=state_frame t.

Definition watched_nonce_exit (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
watched_commit post u after ev rec addr /\
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_watched_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
watched_readable_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
exists hit,watched_nonce_exit post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Watch & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(creation_watched_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key Watch L R Run)
as(u & t & v & At & A & KeyU & Wu & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split.
{ refine(conj Wu(conj (reached_trans _ _ _ _ _ _ Site At)(conj A(conj KeyU _)))).
exists v,t;exact(conj Edit E). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.


Lemma watched_exit_readable post last ev rec ca o hit:
watched_nonce_exit post last ev rec ca o hit ->
readable_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit.
Proof.
intros(u & after & stop & addr & _ & L & R & W & Run);exists u,after,stop,addr.
split;[exact L|split;[exact R|split;[intros i I;apply W;tauto|exact Run]]].
Qed.
End Loss.
End Qz2652.

Module Qz2653.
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
Import Qz2405 Qz240e Qz241c Qz23f4 Qz2408 Qz238f Qz238a Qz23f3 Qz2375 Qz23f5 Qz241f Qz2376 Qz238d Qz2382 Qz23f8 Qz23f9 Qz2428 Qz23c5 Qz2243 Qz2389 Qz252a Qz2530 Qz251a Qz2515 Qz2532 Qz22eb Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz450 Qz188a Qz1386 Qz44f Qz1a9 Qz4a Qz1b3 Qz2c2 Qzde Qz1b0 Qz8b1 Qz23 Qzd52 Qz1be1 Qz41a Qz1c1d Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz6f5 Qzf86 Qze3 Qz5 Qz1e Qz159 Qz4f.
Import Qz222a Qz264a Qz264b Qz264c Qz23fa Qz2421 Qz477.
Import Qz264d Qz2651 Qz2652.
Import Qz2650.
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


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Definition creation_sender_cases (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz238a.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
((exists v,Live ev rec (ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\reached after_sender post after_alive v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\rejection_tail v t ev) \/
exists hit,watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit /\
(hit=true ->forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev))))).

Theorem creation_sender_cases_at pc h t second r input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached frame_iteration s frame_dispatch_call (frame_call_state(before_selection s)pc) ->
reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
state_frame h=state_frame s -> Launch h ->launch_flow r ->
creation_refunds_safe s bs pl rows n bo arr tx log buf address msg fence first lo t ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
creation_sender_cases h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Site Via E Good Result SafeRefund.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Site) Via)as Handler.
intros (pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & Slot & _ & Quiet & _ & (Current & _) & _ & _ & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ pose proof(readable_same bs tx msg fence first h s (eq_sym E) Good)as Initial.
destruct(proj1 Initial ev (proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold gas_cell in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
pose proof(post_getter_room s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->
gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) ev i=gas_cell pre ev i).
{ intros i [old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) rec i=gas_cell pre rec i).
{ intros i I;apply Record;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre (fun i I=>Fields i (or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(creation_post_watch s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
destruct(insufficient_packet _ _ ev o Mp Flow Tail)as[Reject|Warm].
{ exfalso;exact(SafeRefund ev rec _ Stack WatchPost (creation_packet_exit u _ mid t _ last ev r Me Result Out Exit Reject)). }
assert(Cap:gas_cell x ev 216=panSem.Word(n2w 0)).
{ refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
- unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj (conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap)))))) _).
destruct(contract_allocation h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj (Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
refine(conj Allocated(conj (Transfer ca Safe) _)).
pose proof(reach_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey (Transfer ca Safe) L Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Warm))as Alive.
split;[exact Alive|].
destruct(watched_deploy s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow WatchPost Alive)as[(v & Lv & RecV & FieldsV & PathV & HiV & Reject)|Done].
{ left;exists v;exact(conj Lv(conj RecV(conj FieldsV(conj PathV(conj HiV
(creation_packet_exit u _ mid t v last ev r Me Result Out Exit Reject)))))). }
right.
enough(exists hit,watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo
(set_var(strlit "sender")val(set_locals(locals x)z)) last ev rec ca o hit)as(hit & Nonce).
{ exists hit;split;[exact Nonce|intros ->].
intros after stop Reach Eval Stop.
exact(creation_packet_exit u _ mid t after last ev r Me Result Out Exit
(packet_reject_join after stop last ev(collision_packet after stop ev o(path_mapped _ _ _ _ Mp Reach) Flow Eval)
(packet_reject_frame _ _ _ Stop))). }
refine(reach_watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys (reached_trans _ _ _ _ _ _ Iter Site)
(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(watched_nonce s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(watched_collision s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(watched_checks s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done).
Qed.
End Loss.
End Qz2653.

Module Qz2654.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2376 Qz229a Qz242e Qz242c Qz2648 Qz2649 Qz242b Qz21b0 Qz21ad Qz2533 Qz252a Qz2534 Qz251a Qz2515 Qz182f Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz1c21 Qz189f Qz44f Qz1a9 Qz1b3 Qz480 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz10 Qz81 Qz54 Qz1981 Qz165f Qz5 Qz670 Qz12ab Qz1e Qzc.
Import Qz2653 Qz1b0 Qz264d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Definition creation_log_branch (s d y:S) op:Prop:=
exists second h t r,op=(if second:bool then 245 else 240) /\
reached frame_dispatch_call d(creation_body second)h /\state_frame h=state_frame s /\
evaluate(creation_body second,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) /\
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r /\
creation_sender_cases s bs pl rows n bo arr tx log buf address msg fence first lo h t second r /\
(readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\created_key z bs tx msg fence first ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
(exists x,r=Some(Exception(strlit "EvmErr")x) /\state_frame t=state_frame z /\readable_launcher bs tx msg fence first t)).

Lemma creation_log_dispatch (s d u y:S) (b:word 8) pc sys input ctxt s0 k lower kb root stack parent cont tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys frame_iteration s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
d=frame_call_state(before_selection s)pc ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
storage_key_order bs tx ->readable_launcher bs tx msg fence first s ->mapped d ->(w2n b=240 \/w2n b=245) ->
eval d frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,d)=(None,u) ->state_frame y=state_frame u ->
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_loss_shape y ->creation_log_branch s d y (w2n b).
Proof.
intros D start Site Sys Iter TimeSys Disp U P Time Floor SK Fresh M Kind Fetch Call End Prepare Local Frame Before After Nest X Chain Layout Old Lost Shape.
set(op:=w2n b)in *.
assert(Use:forall h t r,reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame d ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->creation_log_branch s d y op).
{ intros h t r Via Eq Run Out.
assert(Which:exists second,op=(if second:bool then 245 else 240) /\function_body(opcode_decl op)=creation_body second).
{ destruct Kind as[->| ->];[exists false|exists true];split;reflexivity. }
destruct Which as(second & Num & Body);rewrite Body in Via,Run.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof(creation_packet_sender bs pl rows n bo arr tx log buf address msg fence first lo s d h t y second r start kb root stack parent cont tail l
Prepare Local Frame Via (eq_trans Eq Frame) Mh Run Out Before After Nest X Chain Layout Old Lost)as Sender.
exists second,h,t,r;refine(conj Num(conj Via(conj(eq_trans Eq Frame)(conj Run(conj Out(conj Sender(conj _ _))))))).
- assert(Fl:Qz477.launch_flow r)by(destruct Out as[(val & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
subst d;exact(creation_sender_cases_at s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P TimeSys Floor SK Before After Layout Local Via (eq_trans Eq Frame)
(readable_same bs tx msg fence first s h (eq_trans Eq Frame) Fresh) Fl
(creation_refunds_at s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l
t y r Before After Nest X Chain Layout Old Lost (mapped_preserved _ _ _ _ Run Mh) Out) Sender).
- intro Loss;refine(creation_loss_guard s bs pl rows n bo arr tx log buf address msg fence first lo y input ctxt s0 k d kb h t second r lower
D Site Via U P Time Floor Frame Layout SK Before After Mh Loss Shape _).
destruct Out as[V|(ex & z & w & E & _)];[now left|right;now exists ex]. }
destruct(source_work_total statement_steps frame_dispatch_call d)as(j & W).
pose proof(reached_dispatch_entry _ d d u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry d(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry d(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution d u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(create_handler_return _ d _ z op rv Kind Cen Hop DL Run)as(h & t & v & At & En & Hr & Fin).
refine(Use h t _ At En Hr _);left;exists v;split;[reflexivity|now rewrite End].
- destruct(create_handler_exception _ d _ z op exn Kind Cen Hop DL Run)as(h & t & At & En & Hr & Fin).
refine(Use h t _ At En Hr _);right;exists exn,(set_var(strlit "err")exn(set_locals(locals d)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.
End Loss.
End Qz2654.

Module Qz2655.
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
Import Qz2405 Qz23f4 Qz238f Qz238a Qz2375 Qz2376 Qz238d Qz2382 Qz2653 Qz264e Qz2652 Qz264d Qz2421 Qz2243 Qz2389 Qz2533 Qz251a Qz2515 Qz2532 Qz222a Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz4a Qzde Qz8b1 Qz1c1d Qze0 Qz81 Qz54 Qz6f5 Qzf86 Qz5 Qz159 Qz4f.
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


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition creation_collision_case (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz238a.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true /\
(forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev)))).



End Loss.
End Qz2655.

Module Qz2656.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1f0d Qz1c13 Qz238f Qz2624 Qz2652 Qz1f38 Qz2243 Qz1c32 Qz1f1e Qz1f3a Qz2151 Qz8b7 Qz3 Qz184e Qz1a9 Qz23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz129a Qze3 Qze97 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz129f Qz129d Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L (x:S)=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb (x:S)=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

(* The only remaining writer is the optional storage clear between
   the two account journal writes. Record the reached call and result. *)
Definition creation_clear_loss (en:S) L ws item kb:Prop:=
exists u v value,reached commit en clear_storage u /\
indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
Rows L u /\Cache ws item kb u /\evaluate(clear_storage,u)=(Some(panSem.Return value),v) /\
~(Rows L v /\Cache ws item kb v).

Theorem watched_commit_layout input ctxt s0 k d post u after ev rec addr L ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Rows L s ->Cache ws item kb s ->cache_placed s ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
watched_commit s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->
Live ev rec (ev+n2w 112)%w u ->
(Rows L after /\Cache ws item kb after) \/creation_clear_loss u L ws item kb.
Proof.
intros D start Site Body Order Before After Seed Prefix Placed Gap
(_ & At & Arg & Read & v & t & Run & E)
((_ & ((Keep & CacheKeep) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct(classic(creation_clear_loss u L ws item kb))as[Lost|Safe];[now right|left].
pose proof(reached_trans _ _ _ _ _ _ Body At)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(cache_slot_below_block s ws bs item(proj1 Prefix)Placed)as(Base & Span).
pose proof(Keep L Seed)as Ru.
pose proof(CacheKeep ws item kb Prefix)as Cu.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L Ru Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof Ru as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Clear:forall x y value,reached commit u clear_storage x ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
read_indexes x bs tx ->transaction_fields_after_record x tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field x tx spec) ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L x ->Cache ws item kb x ->evaluate(clear_storage,x)=(Some(panSem.Return value),y) ->
Rows L y /\Cache ws item kb y).
{ intros x y value A R I F LinksX Sk Rx Cx Eval.
apply NNPP;intros Bad;apply Safe;exists x,y,value.
exact(conj A(conj(conj R(conj I(conj F LinksX)))(conj Sk(conj Rx(conj Cx(conj Eval Bad)))))). }
destruct(commit_journal_layout start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first v addr
M0 Visit ltac:(lia) Base Span Gap Ru Cu Clear (path_mapped _ _ _ _ M0 Visit) RM Index Floor All Order K Before After J Cap Arg Read Run)as(Rt & Ct).
split.
- exact(rows_frame_step t after bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After E Rt).
- exact(cache_frame_eq t after ws item kb bs pl rows n bo arr tx log builder msg fence first E Ct).
Qed.
End Loss.
End Qz2656.

Module Qz2657.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c13 Qz25e8 Qz238f Qz2652 Qz264a Qz2616 Qz2656 Qz1f38 Qz21ad Qz2421 Qz2243 Qz21c0 Qz222a Qz1f1e Qz1f39 Qz8b7 Qzd4 Qz189f Qz184e Qz1a9 Qz4a Qzd52 Qz18 Qzdf7 Qz1374 Qz81 Qz54 Qz1981 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Definition collision_clear (post:S) ev rec kb:Prop:=
exists u after addr ws item L,
watched_commit s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr /\
Live ev rec (ev+n2w 112)%w u /\
cache_placed s ws bs /\storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
creation_clear_loss bs pl rows n bo arr tx log buf address msg fence first lo u L ws item kb.

Theorem collision_refund_loss input ctxt s0 k d kb root stack ev rec tail l (post last t y:S) ca o (r:option(result 64)):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev) ->
mapped t ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
collision_clear post ev rec kb.
Proof.
intros D start Site Body Order Before After N X C Layout Old
(en & post' & stop & addr & Witness & Lu & _ & _ & _ & _ & St & Keep & (Pass & _) & _ & _ & _ & Next & Run & Finish)
Refund M End Bad.
pose proof(Refund post' stop Next Run Finish)as Reject.
apply NNPP;intro Safe;apply Bad.
refine(common_packet_step s post' ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After N X C Layout Old _ _ _).
{ destruct End as[(v & _ & Y)|(ex & z & u & _ & Z & Err & Catch & Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(packet_reject_join post' t y ev Reject(packet_reject_frame t y ev Y) s bs tx msg fence first cont a
Fr0 Gap0 Cls0 Away0 W)as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+ intro L;exact(refund_rows post' y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+ intros ws item key;exact(refund_cache post' y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(after_refund_packet s post' t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject
(caught_packet_tail s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
{ intros q Clear Away Hand Cell.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(watched_commit_layout s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb
D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End Qz2657.

Module Qz2658.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1f0c Qz1c13 Qz2656 Qz1c32 Qz8b7 Qzd4 Qz3 Qz1ead Qz184e Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qz55 Qz5 Qz12ab Qz8f2 Qz1eb3 Qz6ac Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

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

Lemma clear_loss_cut en L ws item kb:
mapped en ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_clear_loss bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->
exists u caller z last value,
reached commit en clear_storage u /\Tables u /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
Rows L u /\Cache ws item kb u /\
reached clear_storage u storage_clear_delete_call caller /\
reached clear_storage u jdel z /\state_frame z=state_frame caller /\
Tables z /\gas_cell z tx 32=gas_cell u tx 32 /\
evaluate(jdel,z)=(Some(panSem.Return value),last) /\
(~(Rows L caller /\Cache ws item kb caller) \/
(Rows L z /\Cache ws item kb z /\~(Rows L last /\Cache ws item kb last))).
Proof.
intros M Order Before After (u & t & ret & Site & Init & Key & Ru & Cu & Run & Bad).
pose proof(path_mapped _ _ _ _ M Site)as Map.
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall x y:S,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros a b Data Dom Byte (Ra & Ca).
assert(G:globals b=globals a)by exact(f_equal snd Data).
assert(E:memory b=memory a)by exact(f_equal fst Data).
split.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a b hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
+ intros;now rewrite G.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a b _ _ Dom Byte _ Ca).
all:intros;first[now rewrite G|now rewrite E]. }
destruct(returning_storage_clear_cut u t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(False_rect _ (Bad(Same u t Early Domain Byte(conj Ru Cu)))).
- exists u,caller,z,last,value.
refine(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At(conj Seen(conj Entry _)))))))).
destruct Init as(Ready & Reads & Floor & Links).
destruct(indexed_storage_clear_reached_call_with_message u caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
split.
+ exact(indexed_transfer_tables_same_data caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked)))).
+ split.
* change(gas_cell(state_frame z)tx 32=gas_cell u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)).
* split;[exact Eval|].
destruct(classic(P caller))as[Good|Lost];[right|now left].
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Good)as(Rz & Cz).
split;[exact Rz|split;[exact Cz|]].
intros Finish;exact(Bad(Same last t(f_equal (@memory_globals _) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Finish)).
Qed.
End Loss.
End Qz2658.

Module Qz2659.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c13 Qz2658 Qz2625 Qz2626 Qz2656 Qz1f1e Qz8b7 Qz3 Qz16e2 Qz25db Qz184e Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz1eb3 Qz6ac Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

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


Theorem clear_scan_loss start en L ws item kb:
mapped start ->reached Qz1e.entry_call start commit en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_clear_loss bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->
exists u caller,
reached commit en clear_storage u /\Tables u /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
Rows L u /\Cache ws item kb u /\
reached clear_storage u storage_clear_delete_call caller /\
~(Rows L caller /\Cache ws item kb caller).
Proof.
intros M Vis Base Span Gap Order Before After Loss.
destruct(clear_loss_cut bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb
(path_mapped _ _ _ _ M Vis) Order Before After Loss)
as(u & caller & z & last & value & Site & Init & Key & Ru & Cu & At & Seen & Entry & Tz & Eq & Eval & [Bad|(Rz & Cz & Bad)]).
- exists u,caller;exact(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At Bad)))))).
- exfalso;apply Bad.
pose proof(reached_trans _ _ _ _ _ _ Vis Site)as Visit.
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
destruct(directory_delete_facts z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(path_mapped _ _ _ _ M Path) Before After High T K (ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))
as(_ & _ & _ & Updates).
pose proof(jdel_directory_rows Qz1e.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
M ltac:(lia) ltac:(lia) Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(directory_delete_cache start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb
M Before ltac:(lia) After T K Rz Base Span Cz Gap RM Path Eval).
Qed.
End Loss.
End Qz2659.

Module Qz265a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238f Qz2657 Qz2659 Qz2627 Qz2628 Qz2151 Qz8b7 Qz1a9 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qze3 Qz5 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Theorem collision_impossible (s start d post:S) ev rec kb:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
collision_clear s bs pl rows n bo arr tx log buf address msg fence first lo post ev rec kb ->False.
Proof.
intros M Site Path Order High After
(en & after & addr & ws & item & L & (_ & Visit & _) & _ & Placed & Gap & _ & Prefix & Loss).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Visit))as At.
destruct(cache_slot_below_block s ws bs item(proj1 Prefix)Placed)as(Base & Span).
destruct(clear_scan_loss bs pl rows n bo arr tx log buf address msg fence first lo start en L ws item kb
M At Base Span Gap Order ltac:(pose proof(proj1 Order);lia) After Loss)
as(u & caller & Clear & Tables & Key & Ru & Cu & Call & Bad).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Clear))as Mu.
apply Bad.
refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Mu Tables Order Key High After Ru Cu Call _).
intros z t ret tab Entered Tz Field T K V Rz Cz Run.
exact(scan_mark_layout z t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab ret
(path_mapped _ _ _ _ Mu Entered) Order After Tz Field T K V Rz Cz Run).
Qed.
End Loss.
End Qz265a.

Module Qz265b.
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
Import Qz8c3 Qzd65 Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz229a Qz2627 Qz184c Qz184f Qz182f Qz1c32 Qz1839 Qzd4 Qz3 Qz17c Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz18 Qz54 Qz55 Qz1829 Qz5 Qz670 Qz12ab Qzc08 Qzf79 Qz889 Qz6a5 Qz159 Qzd60 Qz8c5 Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma created_cache {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first spec dst key value ret hp stop:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word dst ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop<=w2n heap_limit ->
resident_tx_key s dst key ->mapped s ->has_word s(strlit "t")dst ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field H Ptr (Grow & Cap) Sup M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(resident_tx_tables s t bs tx msg fence first spec dst key value ret O
BsR TxR MsgR M Tables Member Sup Field T K V Run)as(Post & Keep & _).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
Theorem created_set_layout {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret buf:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws row kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->created_key s bs tx msg fence first buf ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s tx 56=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")buf ->
has_word s(strlit "value")(n2w 1) ->Rows s ->Cache s ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t /\Cache t.
Proof.
intros RowsP Cache M Order After (Ready & Index & Floor & Links) Field T K V Rows Prefix Run.
set(spec:=Build_record_table 56 20 24 8).
assert(Member:List.In spec tx_rows)by(do 6 right;now left).
destruct(Links spec Member)as(hp & item & H & Slot & Row).
change(gas_cell s tx 56=Word(table_address item))in Slot.
rewrite Slot in Field;injection Field as <-.
pose proof Ready as(h & _ & _ & _ & Ptr & Al & Limit & _).
pose proof(heap_fold s hp h H Ptr)as E;subst h.
assert(Query:resident_tx_key s(table_address item)buf).
{ exists hp,item;refine(conj H(conj eq_refl(conj Row _))).
exact(created_key_row s bs tx msg fence first buf spec hp item Order Member eq_refl Slot H (proj1 Row)). }
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Stop & _ & Span).
pose proof(proj1 Span)as Grow.
split.
2:{ exact(created_cache s t ws row kb bs pl rows n bo arr tx log builder msg fence first spec _ buf (n2w 1) ret hp stop
Prefix Member Slot H Stop Span Query M T K V Run). }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(resident_tx_tables s t bs tx msg fence first spec _ buf (n2w 1) ret O
BsR TxR MsgR M Tables Member Query Slot T K V Run)as(Own & Keep & _).
pose proof(scan_mutable s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run
(or_intror(or_intror(or_intror(or_introl eq_refl)))) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Stop Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(scan_journal_globals s t _ (proj1 M) Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Theorem mark_created_layout {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb addr ret:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
Rows s ->Cache s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R C Map Before After Ready Addr Safe Rs Cs Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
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
destruct(created_set_layout en fin bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
(table_address row)value addr Me
(created_key_keep s en bs tx msg fence first addr (preserve_reservations_frame s en _ _ _ _ _ Entry) Safe)
After LiveE Ce T K V
(rows_frame_step s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Entry Rs)
(cache_frame_eq s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Cs) Body)as(Rf & Cf).
split.
- exact(rows_frame_step fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Rf).
- exact(cache_frame_eq fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Cf).
Qed.
End Qz265b.

Module Qz265c.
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
Import Qz2ef Qz1f0d Qz1c13 Qz229a Qz262a Qz2409 Qz182f Qz23fb Qz2402 Qz1c32 Qz8b7 Qz3 Qz1 Qz450 Qz44f Qz184e Qz23 Qzd52 Qz18 Qze7 Qz2ac Qz5d5 Qze3e Qz81 Qz8b8 Qz11c8 Qz129a Qzbfc Qze3 Qz5 Qzab5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem creation_account_layout input ctxt s0 k sys en z ret lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->has_word en(strlit "addr")target ->
read_indexes en bs tx ->created_key en bs tx msg fence first target ->
Rows en ->Cache en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
Rows z /\Cache z.
Proof.
intros D start main builder Rows Cache Sys Visit U P Time Sponge Before After Work Addr Index Key Ren Cen Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qze7.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
destruct(created_key_reads e bs tx msg fence first target (created_key_keep en e _ _ _ _ _ _ (preserve_reservations_frame en e _ _ _ _ _ eq_refl)Key) (read_indexes_data en e bs tx Index eq_refl eq_refl eq_refl eq_refl))as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ ReadSite)as Bound;change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
pose proof(resident_rows input ctxt s0 k e y result lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D (reached_trans _ _ _ _ _ _ Sys ReadSite) U P Get0 (N.le_trans _ _ _ Time Bound) Sponge Before After target Tk Bk K
(rows_frame_step en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Ren))as Ry.
pose proof(resident_paid_cache input ctxt s0 k sys e y result lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys ReadSite U P Get0 (N.le_trans _ _ _ Time Bound) Work Sponge target Tk Bk K
(cache_frame_eq en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cen))as Cy.
pose proof Ry as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _) & _) & _).
destruct(empty_fresh start sys y (set_var(strlit "a")result(set_locals(locals en)y)) last z main hp ret
M0 (Qz450.declaration_base _ _ _ D) Sys Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
exact(fresh_layout y z hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Out Sponge (proj1 Work) Before After Ry Cy).
Qed.
End Qz265c.

Module Qz265d.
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
Import Qz1f0d Qz1c13 Qz229a Qz2434 Qz265c Qz2629 Qz262a Qz2424 Qz220e Qz182f Qz1c32 Qz1f1e Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz1a9 Qz23 Qz12a0 Qz1aad Qzd52 Qz18 Qz186f Qzdf7 Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem creation_nonce_layout input ctxt initial k sys d (s t:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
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
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Root.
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
destruct(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb
M0 (reached_trans _ _ _ _ _ _ Site At) Base Span Gap Order High After New K Ru Cu A
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) Body)as(Rt & Ct).
split.
- exact(rows_frame_step last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rt).
- exact(cache_frame_eq last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ct).
Qed.
End Qz265d.

Module Qz265e.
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
Import Qz1f0d Qz1c13 Qz229a Qz2629 Qz265b Qz2437 Qz265d Qz2447 Qz2534 Qz2449 Qz1c32 Qz1f1e Qz1f39 Qz8b7 Qz3 Qz44f Qz184e Qz1a9 Qz23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_layout input ctxt initial k sys d (s z:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
Rows z /\Cache z.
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
exact(Frame f z F Rf Cf).
Qed.
End Qz265e.

Module Qz265f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz238f Qz2652 Qz265a Qz2616 Qz2656 Qz2243 Qz182f Qz8b7 Qzd4 Qz3c9 Qz188a Qz1a9 Qz4a Qzde Qz23 Qz1b44 Qzd52 Qz1aff Qz18 Qzdf7 Qz81 Qz5 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Definition commit_packet (pre:S) ev rec kb:Prop:=
(forall a,copy_clear ev rec a ->(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
copy_watch s pre bs tx msg fence first ev rec a) /\
packet_layout_step s pre bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem commit_packet_at input ctxt s0 k d kb ev rec (post en post':S) addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->frame_record ev ->w2n rec+104<=w2n ev ->
watched_commit s bs pl rows n bo arr tx log buf address msg fence first lo post en post' ev rec addr ->
Live ev rec (ev+n2w 112)%w en ->
executing_stack_state post' ev rec ->
(forall q,w2n rec<=w2n q ->memory post' q=memory en q) ->
preserves_reservations en post' bs tx msg fence first ->
commit_packet post' ev rec kb.
Proof.
intros D start Site Body Order Before After KeyGap Fr Bound Witness Lu St Keep Pass.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(collision_impossible bs pl rows n bo arr tx log buf address msg fence first lo s start d post ev rec kb
M0 Site Body Order KeyGap After)as Safe.
split.
{ intros q Clear Away Hand Cell.
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(watched_commit_layout s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb
D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End Qz265f.

Module Qz2660.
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
Import Qz2405 Qz23f4 Qz238f Qz238a Qz2375 Qz2376 Qz238d Qz2382 Qz2653 Qz2652 Qz2655 Qz264d Qz264e Qz2243 Qz2389 Qz2533 Qz251a Qz2515 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qzde Qz8b1 Qz1c1d Qze0 Qz81 Qz54 Qz6f5 Qzf86 Qz5 Qz159 Qz4f.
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


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition watched_after_loss (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz238a.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false))).

Theorem watched_packet_split (h t:S) second r:
creation_refunds_safe s bs pl rows n bo arr tx log buf address msg fence first lo t ->
creation_sender_cases s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
creation_collision_case s bs pl rows n bo arr tx log buf address msg fence first lo h t second r \/
(readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r /\
watched_after_loss h t second r).
Proof.
intros Safe (pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & Old & Warm & prior & ca & Cut & Before & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & [(v & Lv & _ & _ & _ & Hi & Refund)|(hit & Nonce & Reject)]).
- exfalso;refine(Safe ev rec v _ (creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo _ v ev rec Fr Gap Old Lv Hi) Refund).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-;exact Stack.
- pose proof Warm as Weak.
destruct Warm as(W1 & W2 & W3 & W4 & W5 & W6).
assert(OldFields:forall i,(i=168 \/i=176) \/i=88 ->
gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) ev i=gas_cell pre ev i)by(intros;apply W5;tauto).
pose proof(conj W1(conj W2(conj W3(conj W4(conj OldFields W6)))))as Warm.
destruct hit.
+ left;exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19 (split;[assumption|]).
split;[exact Old|split;[exact Warm|]].
exists prior,ca;do 12 (split;[assumption|]);exact(Reject eq_refl).
+ right;split.
* exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19 (split;[assumption|]).
split;[exact Warm|];exists prior,ca;do 10 (split;[assumption|]);exact(watched_exit_readable s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o false Nonce).
* exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19 (split;[assumption|]).
split;[exact Old|split;[exact Weak|]].
exists prior,ca;do 11 (split;[assumption|]);exact Nonce.
Qed.
End Loss.
End Qz2660.

Module Qz2661.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2376 Qz229a Qz265f Qz2438 Qz243d Qz242a Qz243b Qz2660 Qz2421 Qz22eb Qz182f Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz188a Qz1a9 Qzde Qze50 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qze3 Qz1828 Qz5 Qz12ab Qz8b1 Qz1e Qz8f2 Qz1c7.
Import Qzf64 Qz2351 Qz2352 Qz4a.
Import lemmas.
Import Qz2506 Qz71b Qz2375.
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

Theorem packet_after_nonce input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,creation_exit t r stop o /\
reached(creation_body second)h (nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
has_word after(strlit "sender_address")sender /\readable_key bs tx msg fence first after sender /\
has_word after(strlit "contract_address")ca /\created_key after bs tx msg fence first ca /\
executing_stack_state s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre ev) ->parent_push_fits after ev) /\
record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap (pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
PrefixRun & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & _ & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
_ & entry & after & stop & sender & Witness & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(creation_exit_run _ _ _ _ _ _ _ Out Generic (eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p & c & _ & _ & Original & Old & _ & _ & _ & _ & _ & _ & (tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & _).
pose proof(proj1 Pre)as(E0 & C0 & _);pose proof(proj1 Old)as(E1 & C1 & _).
unfold active_child in E0,E1;rewrite E0 in E1;injection E1 as <-;rewrite C0 in C1;injection C1 as <-.
split;[exact Original|].
split.
{ intro Fit;apply(fits_fields pre after ev (Fit pre PrefixRun));intros i I.
transitivity(gas_cell entry ev i).
- unfold gas_cell;apply High.
destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Fields by tauto;apply Log;tauto. }
split.
{ intros i I;unfold gas_cell.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up) i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hi) & _);exact(Hi q H). }
exact(commit_packet_at s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender
D Site (reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post)) SK Before After HighGap Fr Gap Witness LiveU Stack High (proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Theorem packet_begin_from_loss input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
mapped h ->watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,creation_exit t r last o /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after creation_begin site /\
create_flow o /\evaluate(creation_begin,site)=(o,last) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell after ev 168 /\gas_cell site m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first after sender /\created_key site bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
executing_stack_state s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre ev) ->parent_push_fits after ev) /\
record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(packet_after_nonce s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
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
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj Sp (conj Fp Family))))))))).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.

Theorem packet_kind_from_loss input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
mapped h ->watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first after sender /\created_key en bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
executing_stack_state s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre ev) ->parent_push_fits after ev) /\
record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(packet_begin_from_loss input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Ptr).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Path) Next)as Msite.
destruct(creation_kind site last m sp fp ca v (proj1 Msite) Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal (@memory 64 _) Eq:memory en=memory site)as W.
unfold gas_cell;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Eq) New).
Qed.
End Loss.
End Qz2661.

Module Qz2662.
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
Import Qz1f0d Qz1c13 Qz229a Qz2629 Qz265b Qz2437 Qz265d Qz2447 Qz2534 Qz2449 Qz1c32 Qz1f1e Qz1f39 Qz8b7 Qz3 Qz44f Qz184e Qz1a9 Qz23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2.
Import Qz265e Qz2616 Qz1f0c Qz21ab Qz2151 Qz21a8 Qz159 Qzddd Qz1c7 Qze50.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_rows input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>packet_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->Step a ->Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Old ws item L Placed Gap Seed Prefix.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra & Ca).
pose proof Layout as(w & q & _ & Work & _ & _ & _ & C & _).
destruct(live_cache_unique s ws item w q (proj1 Prefix)(proj1 C))as(-> & ->).
destruct(cache_slot_below_block s ws bs item(proj1 Prefix)Placed)as(Base & Span).
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(trace_layout input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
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
- exact(conj(rows_frame_step z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End (proj1 Result))
(cache_frame_eq z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End (proj2 Result))).
Qed.
End Qz2662.

Module Qz2663.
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
Import Qz229a Qz2431 Qz2436 Qz2437 Qz242e Qz2447 Qz2534 Qz182f Qz2449 Qz1f39 Qzd54 Qz8b7 Qz3 Qz44f Qz1a9 Qz1c23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_watch input ctxt s0 k d kb (entry z:S) ca lower m
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped entry ->indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first ->
created_key entry bs tx msg fence first ca ->
FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
creation_trace entry ca z ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
created_key z bs tx msg fence first ca /\
creation_keys entry z /\preserves_reservations entry z bs tx msg fence first /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q).
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp
(a & b & c & v0 & e & f & A & (Del & _ & rv & Done) & B & (Mark & Addr0 & val & Mk) & E & (Visit0 & Arg & ret & Run) & F).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site (reached_trans _ _ _ _ _ _ Dispatch Del) eq_refl Layout (path_mapped _ _ _ _ M Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(resident_mark_created c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)
as(Tv & Pass0 & Hi0 & _).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv
(created_key_keep c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te & Ke).
assert(Keys:creation_keys entry e).
{ intros key H;rewrite(f_equal globals E:globals e=globals v0),
(creation_writer_keys c v0 guestFn_mark_account_created val (proj1 Mc) (or_intror(or_introl eq_refl)) Mk key H),
(f_equal globals B:globals c=globals b),(creation_writer_keys a b guestFn_destroy_storage rv (proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl) Done key H).
now rewrite(f_equal globals A:globals a=globals entry). }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(creation_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite Block in BG;injection BG as <-.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
destruct(creation_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by
(rewrite Keys;[exact Sp|cbn[frame_keys List.map List.In];auto 8]).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (created_key_keep en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
split;[exact Tz|split;[exact Kz|]].
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(creation_writer_keys en fin guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl)) Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
- intros X H;apply(preserve_reservations_frame fin z _ _ _ _ _ Final X),Keep,Own.
apply(preserve_reservations_frame v0 e _ _ _ _ _ E X),Pass0.
apply(preserve_reservations_frame b c _ _ _ _ _ B X).
exact(proj1(proj2 Step X (preserve_reservations_frame entry a _ _ _ _ _ A X H))).
- intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above),(f_equal memory E:memory e=memory v0),Hi0 by exact Low.
rewrite(f_equal memory B:memory c=memory b),High by exact Low.
now rewrite(f_equal memory A:memory a=memory entry).
Qed.
End Qz2663.

Module Qz2664.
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
Import Qz1f0d Qz1c13 Qz229a Qz2629 Qz265b Qz2437 Qz265d Qz2447 Qz2534 Qz2449 Qz1c32 Qz1f1e Qz1f39 Qz8b7 Qz3 Qz44f Qz184e Qz1a9 Qz23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2.
Import Qz265e Qz2616 Qz1f0c Qz21ab Qz2151 Qz21a8 Qz159 Qzddd Qz1c7 Qze50.
Import Qz2661 Qz2662 Qz2663 Qz2660 Qz265f Qz242d Qz243f Qz245d Qz21bf Qz188a Qz1cf9 Qz4a Qzd4 Qz1828 Qz2376.
Import Qzf64 Qz2351 Qz55.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_packet input ctxt initial k sys d (s h t:S) second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(creation_body second)h ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->mapped h ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(Exception(strlit "EvmErr")x)) ->
exists ev rec,executing_stack_state s ev rec /\
executing_stack_state t ev rec /\record_words s t rec /\above_active_frame s t ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss (x & Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(packet_kind_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a & ev & rec & ca & sender & sp & fp & m & en & fin & o &
Back & Result & At & Next & Flow & Run & Cm & Kind & _ & _ & _ & _ & _ & _ & Low & Bound & Room & _ &
Gl & _ & Cell & _ & _ & Outside & Fr & Gap & Stack & T & _ & K & Sp & Fp & Orig & _ & Saved & Above & Watch & Step).
destruct Result as[(v & w & _ & Ret)|(ex & Err & _)];[congruence|].
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(creation_trace_run en fin m ca o (proj1 Me) Cm Kind Cell Flow Run)
as(z & last & Loc & Trace & Guard & Rest & Exit).
destruct(creation_depth en z last m o (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Flow Rest)
as[(_ & _ & Finish)|(v & depth & Ret & _)];[|congruence].
pose proof(eq_trans Back(eq_trans Exit Finish))as End.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor (storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Order Before After Me Te K Gm Trace)as(_ & _ & Keys & Pass & Keep).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q H;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
exists ev,rec;split;[exact Orig|].
split;[exact(executing_stack_data z t ev rec (f_equal (@memory_globals _) End) Ready)|].
assert(Upper:forall q,w2n rec<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite (f_equal (@memory 64 _) End:memory t=memory z);exact(Hi q I). }
split.
{ intros i I;unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(Saved i I). }
split;[intros q I;rewrite Upper by lia;exact(Above q I)|].
split.
2:exact(guard_rows input ctxt initial k sys d s a en z t ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low (fun q H=>Outside q(or_introl H)) Trace End Step).
intros q Clear Away Hand Cell0.
refine(watch_frame s z t _ _ _ _ _ _ _ _ End _).
destruct(Watch q Clear Away Hand Cell0)as(Reg & _ & Apart & Eq).
refine(conj _(conj Ready(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & Tm & Add).
exists more;split;[apply Pass|exact Add].
refine(runtime_tables_heap_frame a en bs tx msg fence first more Tm (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros b Small;apply Outside;left;lia.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Hi;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Hi;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Hi;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.
End Qz2664.

Module Qz2665.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2376 Qz229a Qz242e Qz242c Qz2654 Qz2655 Qz264d Qz242b Qz21ad Qz2533 Qz252a Qz2534 Qz2515 Qz182f Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz1 Qz189f Qz1a9 Qzd52 Qz18 Qz1374 Qz2ac Qz81 Qz54 Qz1981 Qz5 Qz670 Qz12ab.
Import Qz2657 Qz238f Qzdf7 Qz1e Qz188a Qz8b1 Qze3.
Import Qz265a Qz8f2 Qz23 Qz450.
Import Qz3 Qz2664 Qz2616 Qz25e8 Qz2660 Qz5d5 Qz44f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Theorem creation_terminal_at (s d y:S) op input ctxt s0 k kb root stack parent cont tail l sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
state_frame d=state_frame s ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->mapped d ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
creation_log_branch bs pl rows n bo arr tx log buf address msg fence first lo s d y op ->
False.
Proof.
intros D start main Sys Dispatch U P Clock Time Frame Floor Order KeyGap M Before After Nest X Chain Layout Old Lost (second & h & t & r & Num & Via & Eq & Run & Out & Sender & Cases & Guard).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(creation_refunds_at s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l
t y r Before After Nest X Chain Layout Old Lost (mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Via)) Out)as Safe.
destruct(watched_packet_split s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss & Witness)].
- exfalso.
destruct Hit as(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & EqPre & Origin & Entry & At & Outcome & Setup & Body & Flow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & OldWatch & Warm & prior & ca & Cut & PriorLive & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & Nonce & Reject).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold active_child in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
pose proof(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))as Path.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(collision_impossible bs pl rows n bo arr tx log buf address msg fence first lo s start d _ ev rec kb
M0 Site Path Order KeyGap After _).
exact(collision_refund_loss s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k d kb root stack ev rec tail l _ last t y ca o r D Site Path Order Before After Nest X Chain Layout Old
Nonce Reject (mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Via)) Out Lost).
- pose proof(Guard Miss)as G.
destruct G as(en & ca & z & last & o & m & G).
repeat match type of G with _ /\ _ => destruct G as(_ & G) end.
destruct G as(ex & Err & _).
pose proof(path_mapped _ _ _ _ M Via)as Mh.
destruct(guard_packet input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Frame Mh Floor Order KeyGap After Witness (ex_intro _ ex Err))
as(ev & rec & Stack & _ & _ & _ & Watch & Step).
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold active_child in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
destruct Out as[(v & Ret & _)|(exn & a & u & _ & Z & LocalErr & Catch & Y)];[congruence|].
apply Lost.
exact(common_packet_step s t ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After Nest X Chain Layout Old
(caught_packet_tail s t y a u ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After
(mapped_preserved _ _ _ _ Run Mh) Z LocalErr Catch Y) Watch Step).
Qed.
End Loss.
End Qz2665.

Module Qz2666.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz22c0 Qz22c4 Qz22c5 Qz1afa Qz81 Qz1e Qz1b9 Qz8c Qz205f Qz22c2 Qz22c3 Qz21f8 Qzd4 Qz189e Qz1899 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz18 Qz1374 Qz2c Qz10 Qz15af Qz1afe Qz54 Qze97 Qz5 Qzc.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma target_unplaced input ctxt s0 k (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_iteration s ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_iteration,s)=(None,t) ->located_target s msg bs ->~located_target t msg bs ->
unpriced_damage s t.
Proof.
intros D start Site M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & _)
(hp & _ & _ & _ & H & _ & Max & _ & _ & _ & Msg & Bound & _) Run Located Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(source_work_total statement_steps frame_iteration s)as(j & W).
exists j;split;[exact W|].
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & Grade & End & Cost)];[now left|].

set(en:=frame_call_state(before_selection s)pc)in *.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(classic(cleanup_step s t j))as[Cleanup|Non];[now left|right].
exists pc,op;refine(conj Pc(conj Fetch _));intro Price.
assert(Kept:active_child u ev /\gas_cell u ev 112=gas_cell s ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory u a=memory s a)).
{ destruct Price as[Simple|Short].
2:{ exact(short_target_words en u ev rec op Short Fetch M Fr Gap (proj1 Xs) Call). }
destruct(priced_partition op Simple)as[Check|LoadCase].
- destruct(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Check Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call)as(Y & Ptr & Upper & _).
exact(conj(proj1(proj1(proj1 Y)))(conj Ptr Upper)).
- exact(load_target_words input ctxt s0 k en u root stack ev rec tail l op D
(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc) LoadCase Fetch M Nest Xs Call). }
destruct Kept as(New & Ptr & Upper).
exfalso;apply Bad;intros child Act.
change(active_child (state_frame t) child)in Act;rewrite End in Act.
change(active_child u child)in Act;unfold active_child in Act,New;rewrite New in Act;injection Act as <-.
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;unfold gas_cell;rewrite(f_equal memory End:memory t=memory u).
refine(conj(eq_trans Ptr Slot)(conj _(conj Key Place))).
destruct Place as[->|High];[|rewrite Upper by exact High;exact Field].
pose proof(executing_stack_floor s ev rec (proj1 Xs))as Low.
destruct(priced_dispatch_footprint en u ev rec hp op
Price Fetch M Fr Low Gap(proj1(proj1 Xs)) H Max Call)as(_ & _ & Keep).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);exact Field.
Qed.
End Qz2666.

Module Qz2667.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz22cf Qz2366 Qz20c3 Qz22b2 Qz21bf Qz234f Qz2338 Qz2553 Qz1cfd Qz2060 Qz205f Qz2557 Qz21f8 Qz1f4d Qz8b7 Qzd4 Qz3 Qz3c9 Qz189e Qz188a Qz44f Qz1a9 Qz4a Qz1b3 Qzde Qz1b0 Qz8b1 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz2c Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz1895 Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.




Import Qz235a.

Theorem creation_query input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->located_target s msg bs ->((op=49 \/op=63 \/op=59) \/op=60 \/op=71) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Loc Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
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

destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
assert(Clear:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Pair:bank_words s t ev rec /\ gas_cell t ev 112=gas_cell s ev 112).
{ destruct Pair as((((A & T & _) & _) & Obs) & Ptr).
exact(creation_observed s t ev rec tail root stack Spill N A T Obs Ptr (Saved ev rec tail(conj Ev(conj Cur Spill)))). }
destruct Kind as[Acc|[->| ->]].
- split.
+ destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as((((Xt & _) & _ & Obs) & _) & _);exact(conj Xt Obs).
+ exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Acc Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- split.
+ destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as((((Xt & _) & _ & Obs) & _) & _);exact(conj Xt Obs).
+ exact(proj2(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell)).
- pose proof(Loc ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
pose proof(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak)as W.

destruct(W _ D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call (or_intror Clear) Hand Cell)as(Bank & _ & Keep).
exact(conj Bank Keep).
Qed.

Theorem creation_after_query input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->located_target s msg bs ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->
creation_pending s t (fun en op=>R en op /\~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71)).
Proof.
intros D start main builder Copy Loc Root At U P Time Floor Before After KeyGap Sep Bank Live Old Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
exact(creation_query input ctxt s0 k sys en u (w2n op) lower bs pl rows n bo arr tx log buf address msg fence first lo
D (Copy en eq_refl) Loc Hit Root (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After KeyGap
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Old)).
Qed.
End Qz2667.

Module Qz2668.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz234f Qz2338 Qz2553 Qz20ab Qz20ae Qz20b3 Qz20b2 Qz2060 Qz205f Qz1f4d Qzfb0 Qzd7b Qz1b3 Qz1b0 Qz8b1 Qz127b Qz18 Qz1374 Qz2c Qz2ac Qz188c Qz81 Qz54 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.



Theorem creation_after_log (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (R:S->word 8->Prop):
mapped start ->reached Qz1e.entry_call start frame_iteration s ->
guest_arenas s ->log_ready s bs tx msg fence first ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\~160<=w2n op<=164).
Proof.
intros M At Arena Res Sep Bank Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Reach.
pose proof(path_mapped _ _ _ _ M Reach)as Men.
pose proof(selected_buffer start s en eq_refl (N.le_refl _) Bank)as Bn.
destruct(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy en eq_refl ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((((A & C & _) & _) & Obs) & _).
refine(creation_observed en u ev rec tail root stack Spill N A C Obs _
(creation_frame s en eq_refl Saved ev rec tail(conj Ev(conj Cur Spill)))).
assert(Pen:packet_state en ev rec [])by
(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r []|intros tab stride _ _ _ p r b len []]]).
assert(Tail:log_tail_apart en ev [])by(intros l' d c _ _ _ _ _ p r b len []).
pose proof(reserved_log_transfer s en bs tx msg fence first ev eq_refl (Res ev Ev))as ResE.
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _).
pose proof(reserved_frozen_log en ev rec [] l bs tx msg fence first hp P Pen (proj2(proj2(proj2 X))) ResE Tail Rt Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & _ & _ & _ & Slots & _).
exact(Slots 112(or_introl eq_refl)).
Qed.
End Qz2668.

Module Qz2669.
Import Qze2e Qz182c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21bc Qz234f Qz2338 Qz2553 Qz235a Qz2277 Qz181e Qz22a2 Qz227b Qz20b3 Qz20b2 Qz21dd Qz1bf4 Qz2060 Qz205f Qz184b Qz2539 Qz25a6 Qz21e9 Qz22e5 Qz2580 Qz2555 Qz22dd Qz20c8 Qz22a6 Qz22a7 Qz1f39 Qz21a8 Qz21f8 Qz1f3a Qz22dc Qz1f4d Qz8b7 Qzd4 Qz3 Qz450 Qz138d Qz189e Qz44f Qzd7b Qz1a9 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1b51 Qz18 Qz1765 Qz2c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz129f Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.

Theorem creation_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post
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
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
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
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & Reg & _).
destruct(proj1 Xt)as(A & Cnew & _).
refine(creation_observed s t ev rec tail root stack Spill N A Cnew Obs _ (Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
exact(proj2(proj2(tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _
D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call (conj Cls Rx) Hand Cell))).
Qed.

Theorem creation_after_tstore input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>93).
Proof.
intros D start main Sys At U P Time Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(creation_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After Fields Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.

Theorem creation_sload_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->message_warm_order s msg ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks Warm (head & cell & dir & floor & packet & stop & G & O & BA & Low & _) After Fields Key Kpl PL Layout Post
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
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt & Obs) & _).
destruct(proj1 Xt)as(A & Cnew & _).
refine(creation_observed s t ev rec tail root stack Spill N A Cnew Obs _ (Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
Qed.

Theorem creation_after_sload input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->message_warm_order s msg ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>84).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks Warm G Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:record_storage_context en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(creation_sload_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Sponge Nib KeyGap Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Warm Ge After Fields Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.

Theorem creation_sstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks (head & cell & dir & floor & packet & stop & G & O & BA & Low & Older) After Key Kpl PL Layout Post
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
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:beacon_state s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(saved_store_reservations input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L (proj1 Ix) (Loc ev Ev) LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres & Et & Ct).
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))
as(cm & target & Ptr & Cell & Slot & Lookup).
destruct(Loc ev Ev)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w ->
(forall i,i<=192 ->i<>112 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(located_sstore_word input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call
_ ltac:(lia) H (conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(creation_observed s t ev rec tail root stack Spill N Et Ct _ _ (Saved ev rec tail(conj Ev(conj Cur Spill)))).
- intros a (Obs & Diff).
assert(Bound:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- unfold gas_cell;apply Keep.
+ rewrite Off by lia;lia.
+ intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite frame_slot_offset in Q by(pose proof(w2n_lt ev);lia);lia.
+ intros m Im A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.

Theorem creation_after_sstore input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>85).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks G Before After Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:record_storage_context en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(creation_sstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Sponge Nib KeyGap Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Ge After Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.

Theorem creation_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
located_target s msg bs ->remaining_links s tx ->head_orders msg tx s ->
log_ready s bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Marks Orders Res Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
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
destruct(destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & Keep).
destruct(destruct_message_records input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(_ & _ & Ptr & High).
refine(creation_observed s t ev rec tail root stack Spill N Et Ct _ Ptr (Saved ev rec tail(conj Ev(conj Cur Spill)))).
intros a ([(i & I & ->)|HiA] & Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
Qed.

Theorem creation_after_destruct input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->located_target s msg bs ->remaining_links s tx ->head_orders msg tx s ->
log_ready s bs tx msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>255).
Proof.
intros D start main Sys At U P Time Floor Loc Marks Orders Res Before After Layout Post Sep Bank Live Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(creation_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks)
(orders_memory msg tx s en eq_refl Orders)
(fun e A=>reserved_log_transfer s en bs tx msg fence first e eq_refl (Res e A))
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.
End Qz2669.

Module Qz266a.

Import Qze2e.
Import Qz2538 Qz2529 Qz2516 Qz2589 Qz20b2.
Import Qz2060 Qz22e5 Qz2598 Qz2599 Qz259b Qz259d Qz259f Qz25a1 Qz25a3 Qz25a4 Qz25a7 Qz25a8 Qz2548 Qz25e5 Qz22e0 Qz3d1 Qz22df Qz182c.
Import Qz159 Qz15af.
Import Qz25e6 Qz1736 Qz1bc.
Import Qz22de.
Import Qz1765 Qz1631 Qz138d.
Import Qz25e7.
Import Qz1c32.
Import Qz22dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz2359 Qz44f Qz1aac Qz8f2 Qz223f Qz8b7 Qz450 Qz5f7 Qz1f4d Qz8b1 Qz2238 Qz25e8 Qz2234 Qz21a8 Qzd52 Qz2232 Qz186f Qz5d5 Qz205f Qz1374 Qz2e5 Qz23 Qz2ac Qz18 Qz1e Qz189a Qz1da Qz1afa Qze3 Qz81 Qz55.
Import Qz258e Qz21b0 Qz21ad Qz1f39 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qzf46 Qzf Qz2c Qz10 Qz5 Qzc.
Import Qz235f.
Import Qz54 Qz222a Qz480 Qz23cc Qz25e9 Qz1b56 Qzfc Qz477.
Import Qz2392 Qz2362 Qz21c2 Qz2243 Qz21ba Qz1f3a Qz25eb Qz25ea Qz21b7.
Import Qz2393 Qz2394 Qz2395.
Import Qz21dc Qz21dd Qz22c4 Qz21db Qzd4.
Import Qz23ef.
Import Qz23c4 Qz23f0 Qz23f1 Qz2429.
Import Qz245f Qz2513.
Import Qz25ed Qz2517 Qz2522 Qz22eb Qz21bf Qz235a Qz68.
Import Qz253c Qz2515.
Import Qz2554.
Import Qz25f2 Qz21ae Qz1305 Qzf26 Qz1b42 Qz189f Qz129f.
Import Qz25f5 Qz184b Qz133e.
Import Qz2612.
Import Qz2647 Qz1cfc Qz1b51.
Import Qz2654 Qz2665 Qz8b8 Qz251a.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Qz20b3 Qz2092 Qz20f8 Qz21f8 Qz2666 Qz22ce Qz22d1 Qz22d2 Qz21de Qz127b.
Import Qzdf7 Qz2338 Qz234f Qz2553 Qz208f Qz2667 Qz2668 Qz2669 Qz23cb Qz2350 Qz15af Qz1582 Qz1594 Qze6a Qze6b.
Import Qz23ee Qz23e2 Qz23de Qz23dd Qz23dc Qz23d7 Qz2231 Qz86c Qz63 Qz186f Qz630.

Section LogCases.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).



Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb (x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Definition funds_obstruction (s d y:S) op:Prop:=
let f:=opcode_decl op in
exists ev h t r,active_child s ev /\reached frame_dispatch_call d(function_body f)h /\state_frame h=state_frame s /\
evaluate(function_body f,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z v,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,v) /\state_frame y=state_frame v)) /\
((funds_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f ev /\
(remaining_links s tx ->
paid_key_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f ev /\
~readable_target bs tx msg fence first s ev)) \/
(funds_transfer f h t r ev /\exists pre,
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
~paid_ready bs pl rows n bo arr tx log buf msg fence first h pre ev /\
(remaining_links s tx ->~readable_target bs tx msg fence first s ev))).

Lemma located_funds_safe s d y op:
remaining_links s tx ->(forall ev,active_child s ev ->readable_target bs tx msg fence first s ev) ->
~funds_obstruction s d y op.
Proof.
intros Links Loc (ev & h & t & r & Active & _ & _ & _ & _ & Cases).
destruct Cases as[(_ & Failed)|(_ & pre & _ & _ & _ & Failed)].
- exact(proj2(Failed Links)(Loc ev Active)).
- exact(Failed Links(Loc ev Active)).
Qed.

Definition creation_writers (_:S)(op:word 8):Prop:=
(List.In(w2n op)packet_writers /\~160<=w2n op<=164) /\
~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71).

Definition creation_tstore_left (s:S)(op:word 8):=creation_writers s op /\w2n op<>93.
Definition creation_sload_left (s:S)(op:word 8):=creation_tstore_left s op /\w2n op<>84.
Definition creation_sstore_left (s:S)(op:word 8):=creation_sload_left s op /\w2n op<>85.

Lemma creation_boundary (s t:S):
creation_pending s t (fun en op=>creation_sstore_left en op /\w2n op<>255) ->record_launch s t.
Proof.
intros (pc & op & u & Pc & Fetch & Site & Call & End & (_ & Early & Short) & Other).
destruct Other as((((((Bytes & Logs) & Accounts) & Store) & LoadNo) & Sstore) & Kill).
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes Accounts Store LoadNo Sstore Logs Kill.
unfold packet_writers in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros [Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try (cbn[jump_byte extended_swap_byte]in *;lia).
exact(launch_outside_stack_effect op Launch Test).
Qed.

(* A return preserves all four properties. Only dispatch can break one. *)
Definition paid_record_loss (head:S) cut C G:Prop:=
creation_loss head msg bs tx fence first record_launch cut C G \/
saved_loss bs tx msg fence first head (fun s t=>record_launch s t /\creation_links s) cut C G \/
target_loss head msg bs (fun s t=>record_launch s t /\remaining_links s tx /\target_change head t msg /\
saved_callers bs tx msg fence first s /\creation_links s) cut C G \/
mark_loss head tx (fun s t=>record_launch s t /\located_target s msg bs /\
saved_callers bs tx msg fence first s /\creation_links s) cut C G.

(* The launcher proof can use all four facts at once, independently of
   which fact was lost. Keep the actual handler return or exception. *)
Local Abbreviation launch_facts:=(launcher_state bs tx msg fence first).
Definition launch_head (start x:S):Prop:=
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\
banked_buffer_head start x /\joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x).

Definition launch_loss (start head:S) cut (C G:S->Prop):Prop:=
exists x y,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
launch_head start x /\launch_head start y /\metered_head x /\Good x /\
launch_facts (dec_clock x) /\launch_handler (dec_clock x) y (created_residual (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo) /\
readable_head bs tx msg fence first y /\~located_target y msg bs.

Lemma launch_loss_at input ctxt s0 k lower (head:S) cut C G:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->mapped head ->reached Qz1e.entry_call start driver head ->
(forall en,reached Qz1e.entry_call start begin_generic en ->cut<=clock en ->guest_arenas en) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->launch_head start x) ->
past_meter head cut ->
(forall x,Qzf46.driver_prefix head x ->cut<clock x ->Good x) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
C x ->G x ->launch_head start x ->launch_facts (dec_clock x) ->launch_setup bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) /\
paid_setup bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) /\
creation_setup bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) /\
getter_bridge (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo /\
(forall y,launch_handler (dec_clock x) y (after_residual (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo) ->
launch_handler (dec_clock x) y (created_residual (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo))) ->
paid_record_loss head cut C G ->launch_loss start head cut C G.
Proof.
intros D start U P Floor M At Arena Past Credit Earlier Setup Loss.
assert(Build:forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<=clock y ->clock y<clock x ->C x ->G x ->C y ->G y ->
located_target (dec_clock x) msg bs ->remaining_links (dec_clock x) tx ->
saved_callers bs tx msg fence first (dec_clock x) ->creation_links(dec_clock x) ->
record_launch (dec_clock x) y ->~launch_facts y ->launch_loss start head cut C G).
{ intros x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch Bad.
pose proof(Past x Tr On ltac:(lia))as Pre.
pose proof(Past y (Qzf46.prefix_next head x y Tr On Run) Next Bound)as Post.
pose proof(Credit x Tr On ltac:(lia))as Meter.
pose proof(Earlier x Tr ltac:(lia))as Packet.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Tr))as Loop.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
assert(Arenas:forall en,reached frame_iteration(dec_clock x) begin_generic en ->guest_arenas en).
{ intros en R;apply(Arena en(reached_trans _ _ _ _ _ _ Iter R)).
pose proof(reached_exit_clock _ _ _ _ R)as Time;rewrite Run in Time;cbn[snd]in Time;lia. }
pose proof(launch_handler_loss start (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Launch (proj1 Post) Arenas
(conj Loc(conj Marks(conj Saved Links))) Bad)as Handler.
pose proof(Setup x Tr On ltac:(lia) Cx Gx Pre (conj Loc(conj Marks(conj Saved Links))))as(Ready & PaidReady & CreateReady & Bridge & Success).
pose proof(Qz23dc.launch_switch x (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Meter eq_refl
(Qz1310.indexed_handles_frame (dec_clock y) y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1(proj2(proj2 Post))))
Arenas Ready Handler)as Gap.
pose proof(exclude_quiet_launch input ctxt s0 k (dec_clock x) y bs tx msg fence first D Iter Gap)as Rest.
pose proof(paid_or_create_at start (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) (proj1 Post) Arenas Bad Rest)as Cases.
pose proof(actual_launch_at input ctxt s0 k lower (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo D U P Iter ltac:(rewrite Run;cbn[snd];lia) Arenas
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) PaidReady Cases)as ActiveLaunch.
pose proof(paid_residual_at input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Iter ltac:(rewrite Run;cbn[snd];lia) PaidReady ActiveLaunch)as Paid.
pose proof(creation_gap_at (dec_clock x) y bs tx msg fence first
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Paid)as Switch.
pose proof(reached_create_loss bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) y CreateReady Switch)as Generic.
pose proof(reached_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) y
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Generic)as Sender.
pose proof(Success y (Bridge y start (proj1 Post) Bad Sender))as Created.
pose proof(readable_after_launch (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo y Created)as NewHead.
exists x,y;exact(conj Tr(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy
(conj Pre(conj Post(conj Meter(conj Packet(conj (conj Loc(conj Marks(conj Saved Links))) (conj Created NewHead)))))))))))))))). }
destruct Loss as[Creation|[Suspended|[Target|Mark]]].
- destruct Creation as(x & y & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Marks & Saved & Links & Bad & Launch).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & _ & _ & Good);exact(Bad(creation_frame y (dec_clock y) eq_refl Good)).
- destruct Suspended as(x & y & rec & p & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Marks & Saved & (Launch & Links) & Edge & Lost).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & _ & Good & _);exact(Lost(Good rec p Edge)).
- destruct Target as(x & y & ev & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Active & Bad & (Launch & Marks & _ & Saved & Links) & _).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(Good & _);exact(Bad(Good ev Active)).
- destruct Mark as(x & y & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Marks & Bad & _ & Launch & Loc & Saved & Links).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & Good & _);exact(Bad Good).
Qed.

Lemma paid_mark_trace input ctxt s0 k sys lower bound head kb (G:S->Prop) dst x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
past_meter head bound ->lower<=bound ->bound<clock x ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->remaining_links head tx ->
creation_links (dec_clock(initial_frames head)) ->
saved_callers bs tx msg fence first (dec_clock(initial_frames head)) ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
(forall z,Qzf46.driver_prefix head z ->clock x<=clock z ->Layout start kb z /\G z) ->
(forall z,Qzf46.driver_prefix head z ->clock x<=clock z ->Good z) ->
(forall z,G z ->transaction_fields_after_record z tx) ->
(forall v,G v ->message_warm_order v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+journal_bytes<=floor /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock v)) ->
(forall v,G v ->record_storage_context (dec_clock v) bs pl rows n bo arr tx log buf address msg fence first) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)evm_key_name=Some(ValWord kb)) ->mapped head ->
(forall z,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo z /\banked_buffer_head start z /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock z)) ->
~readable_launcher bs tx msg fence first (dec_clock x) ->
storage_key_order bs tx ->paid_record_loss head (clock x) (Layout start kb) G /\
readable_boundary bs tx msg fence first head (clock x).
Proof.
intros D start At Sys Route Time U P Credit LeBound Lt Sponge LogStart KeyGap JournalEnd To End HeadSlot SeedMarks CreationSeed SavedSeed Prefix On States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey M Past Fail StorageOrder.
assert(Filter:forall z out,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->remaining_links (dec_clock z) tx ->
((located_target (dec_clock z) msg bs /\~located_target out msg bs) \/mark_damage (dec_clock z) out tx) ->
residual_call_damage (dec_clock z) out /\
(account_reader_step (dec_clock z) out ->call_records (dec_clock z) out tx msg) /\
(located_target (dec_clock z) msg bs ->protected_record_step (dec_clock z) out ->
call_records (dec_clock z) out tx msg /\located_target out msg bs) /\
(located_target (dec_clock z) msg bs ->~located_target out msg bs ->
root_account_damage (dec_clock z) out msg)).
{ intros z out Path Guard Bound Run MarkSeed Loss.
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head z Path))as Loop.
destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path))as MapZ.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Tick.
pose proof(proj1(proj1(proj1 J)))as Rt.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(consumer_arenas start z frame_loop lower M0 (Qz450.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
assert(Buffer:forall e,active_child (dec_clock z) e ->placed_frame_buffer (dec_clock z) e).
{ intros e Active;destruct Bank as(ev & rec & tail & root & stack & Live & _ & _ & _ & _ & Buf & _).
change(active_child z e)in Active;unfold active_child in Active;rewrite(proj1(proj1 Live))in Active;injection Active as <-;exact Buf. }
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
split.
- exact(account_reader_records input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Sys SysIter U P Time Sponge MapZ Tick J Run).
- destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & Rows) & Gz).
split;[exact(protected_record_preservation input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log msg fence first buf address lo items kb
D Sys SysIter U P Time Sponge MapZ Tick J Arena
(proj1(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl)) Buffer KeyGap JournalEnd (Orders z Gz)
(rows_frame_step z (dec_clock z) bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items LogStart JournalEnd eq_refl Rows) SP Nib Kpl PL
(StableKey _ _ (buffer_prefix_reached head z Path))
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl (proj1(States z Path Bound)))
(Storage z Gz) (WarmOrd z Gz) MarkSeed
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A)) Run)|].
exact(account_target_loss input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Sys SysIter U P Time Sponge MapZ Tick J Arena
(proj1(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl)) Buffer Run). }
refine(classify_call_damage input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Iter MapZ Tick Rt (Orders z(proj2(States z Path Bound))) Sponge Arena
(proj1(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl))
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
(proj2(proj2(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl))) Buffer Run Loss _).
destruct Loss as[(Before & After)|Damage].
- exact(target_unplaced input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Iter MapZ Tick Rt Run Before After).
- exact(damage_unpriced start (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
MapZ Tick Rt Run Damage). }
assert(Restore:forall z,Qzf46.driver_prefix head z ->clock x<=clock z ->
forall mid ep,state_frame mid=state_frame(dec_clock z) ->evaluate(epilogue_call,mid)=(None,ep) ->call_records mid ep tx msg).
{ intros z Path Bound mid ep Frame Epi.
destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base) & Gz).
destruct(Storage z Gz)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Addr).
assert(Mid:mapped mid).
{ change(mapped(state_frame mid));rewrite Frame;exact(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)). }
assert(Live:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
exact(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo z mid Frame Live)
LogStart JournalEnd ltac:(change(2701132496<=w2n bs)in Sponge;lia) Addr Epi). }
assert(Boundary:forall z out,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->enters_loop frame_guard out=true ->clock x<=clock out ->
remaining_record_damage (dec_clock z) out ->record_pop (dec_clock z) out tx msg bs \/record_launch (dec_clock z) out).
{ intros z out Path Guard Cut Run Next TimeOut.
destruct(Past out (Qzf46.prefix_next head z out Path Guard Run) Next TimeOut)as(_ & _ & J).
apply(record_boundary (dec_clock z) out tx msg bs (path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)) Run Next (Restore z Path Cut)).
- destruct J as(_ & (ev & rec & aa & ak & Fr & Lo & Gap & Stack & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))).
- destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B & _).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
assert(BothLoss:forall z out,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->enters_loop frame_guard out=true ->clock x<=clock out ->
readable_launcher bs tx msg fence first (dec_clock z) ->
((saved_callers bs tx msg fence first (dec_clock z) /\
(saved_callers bs tx msg fence first(dec_clock out) ->remaining_links out tx ->located_target out msg bs ->creation_links (dec_clock out) ->False)) \/
~readable_launcher bs tx msg fence first out) ->
remaining_record_damage (dec_clock z) out ->record_launch (dec_clock z) out).
{ intros z out Path Guard Bound Run Next TimeOut Live Loss Dmg.
pose proof Live as(Located & Links & _ & Matched).
destruct(Boundary z out Path Guard Bound Run Next TimeOut Dmg)as[Pop|Launch];[exfalso|exact Launch].
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base) & Gz).
destruct(Storage z Gz)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Addr).
destruct(PopState z Gz)as(cell & dir & floor & packet & stop & Len & Fit & _ & Output & Array & Height & Gpre).
assert(LiveZ:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
rewrite Len in Sep,LiveZ.
apply(creation_matches _ Matched).
destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
refine(saved_finish_creation input ctxt s0 k lower sys head (dec_clock z) out
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M0 (Qz450.declaration_base guestAst _ s0 D) Sys SysIter U P Time PL LogStart JournalEnd
Output Array Height SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Route) StorageOrder
(selected_buffer start z (dec_clock z) eq_refl ltac:(change(clock z-1<=clock z);lia) Bank)
Located _).
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B & _);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Placed:driver_stack_placed out).
{ destruct(Past out (Qzf46.prefix_next head z out Path Guard Run) Next TimeOut)
as(_ & _ & _ & (ev & rec & aa & ak & Fr & Lo & Gap & Stack & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))). }
destruct Loss as[(Saved & Lost)|Lost].
- exact(saved_pop_cases bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop
(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)) Gpre LiveZ Fit LogStart JournalEnd
ltac:(change(2701132496<=w2n bs)in Sponge;lia) Addr PlFence BoFence Sep Bank J Links Limit Placed Matched Saved Lost Pop).
- exact(readable_pop_cases bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop
(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)) Gpre LiveZ Fit LogStart JournalEnd
ltac:(change(2701132496<=w2n bs)in Sponge;lia) Addr PlFence BoFence Sep Bank J Links Limit Placed Live Lost Pop). }
split.
2:{ intros z out Path Guard Bound Run Next TimeOut Live Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut Live (or_intror Lost)). }
assert(AtLoss:forall z out,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->enters_loop frame_guard out=true ->clock x<=clock out ->
located_target (dec_clock z) msg bs ->remaining_links (dec_clock z) tx ->saved_callers bs tx msg fence first (dec_clock z) ->
creation_links (dec_clock z) ->
(saved_callers bs tx msg fence first(dec_clock out) ->remaining_links out tx ->located_target out msg bs ->creation_links (dec_clock out) ->False) ->
remaining_record_damage (dec_clock z) out ->
record_launch (dec_clock z) out).
{ intros z out Path Guard Bound Run Next TimeOut Located Links Saved Matched Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut
(readable_old bs tx msg fence first (dec_clock z)(conj Located(conj Links(conj Saved Matched))))
(or_introl(conj Saved Lost))). }
unfold paid_record_loss.
refine(first_paid_loss head msg bs tx _ _ _ _ (clock x) (Layout start kb) G pl rows n bo arr log (BuilderKeyBuffer buf) fence first
CreationSeed SavedSeed (located_seed head msg bs dst HeadSlot To End) SeedMarks States _ _ _ _ _ x Prefix On (N.le_refl _) _).
- intros z Path _ Bound.
destruct(proj1(States z Path Bound))as(ws & item & L & _ & _ & _ & _ & _ & _ & prior &
(rn & _ & _ & _ & _ & Runtime & _) & _);exact Runtime.
- intros z out Path Guard Cut Run Next TimeOut Before Links Saved Matched After.
destruct(Filter z out Path Guard Cut Run Links (or_introl(conj Before After)))as(A & Records & Self & B).
split.
+ refine(AtLoss z out Path Guard Cut Run Next TimeOut Before Links Saved Matched (fun _ _ H _=>After H) _).
apply remaining_record_cases;[exact(other_target_damage _ _ tx msg A (B Before After) Records)|].
intro Hit;exact(After(proj2(Self Before Hit))).
+ split;[exact Links|split;[|exact(conj Saved Matched)]];apply NNPP;intro Stable;apply After;intros ev Active.
exact(root_target_location head out ev msg bs dst To End Stable Active).
- intros z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched Lost Damage.
destruct(Filter z out Path Guard Bound Run Links (or_intror Damage))as(A & B & Self & _).
split;[|exact(conj Loc(conj Saved Matched))].
assert(Dmg:remaining_record_damage (dec_clock z) out).
{ apply remaining_record_cases;[split;[exact A|intro Hit;exact(Lost(proj2(B Hit)Links))]|].
intro Hit;exact(Lost(proj2(proj1(Self Loc Hit))Links)). }
refine(AtLoss z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched (fun _ L _ _=>Lost L) Dmg).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
split;[|exact Matched].
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(consumer_arenas start z frame_loop lower M0 (Qz450.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
destruct(source_work_total statement_steps frame_iteration (dec_clock z))as(j & W).
enough(Pending:saved_pending (dec_clock z) out j saved_destruct_left).
{ destruct(saved_boundary _ _ _ Pending)as[Finish|Launch];[|exact Launch].
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched (fun Ok _ _ _=>Bad Ok)
(ex_intro _ j(conj W(or_introl Finish)))). }
destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
pose proof(Qzf46.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl (proj1(States z Path Bound)))as LayoutZ.
pose proof(selected_buffer start z (dec_clock z) eq_refl ltac:(change(clock z-1<=clock z);lia) Bank)as BankZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(saved_after_destruct input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time Sponge Loc Marks (conj (WarmOrd z Gz) (Orders z Gz))
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
LogStart JournalEnd LayoutZ Jout Live BankZ J Saved Bad _).
refine(saved_after_log start (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
M0 Iter Arena (fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
Live BankZ (fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_sstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (Storage z Gz)
LogStart JournalEnd (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_sload input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (WarmOrd z Gz) (Storage z Gz)
LogStart JournalEnd (Orders z Gz) (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_self input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys SysIter U P Time Sponge Loc Jout Live BankZ J Saved Bad _).
refine(saved_after_tstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time LogStart JournalEnd (Orders z(proj2(States z Path Bound)))
(StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_extcopy input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live
BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_accounts input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live
BankZ J
LayoutZ Saved Bad _).
exact(saved_after_range input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
D (path_mapped _ _ _ _ M0 Loop) Iter Live
BankZ
Arena Run W Saved Bad Sponge
(fun en Eq=>proj2(proj2(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)))).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
destruct(source_work_total statement_steps frame_iteration (dec_clock z))as(j & W).
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(consumer_arenas start z frame_loop lower M0 (Qz450.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
destruct(creation_after_short start (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path))
(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z
(proj1(Past z Path Guard Bound))) Run W Matched Bad)as[Finish|Dispatch].
2:{ destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(selected_buffer start z (dec_clock z) eq_refl ltac:(change(clock z-1<=clock z);lia) Bank)as BankZ.
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
apply creation_boundary.
pose proof(Qzf46.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl (proj1(States z Path Bound)))as LayoutZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(creation_after_destruct input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_sstore_left
D Sys SysIter U P Time Sponge Loc Marks (conj (WarmOrd z Gz) (Orders z Gz))
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
LogStart JournalEnd LayoutZ Jout Live BankZ J Matched Bad _).
refine(creation_after_sstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_sload_left
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (Storage z Gz)
LogStart JournalEnd (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
refine(creation_after_sload input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_tstore_left
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (WarmOrd z Gz) (Storage z Gz)
LogStart JournalEnd (Orders z Gz) (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
refine(creation_after_tstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_writers
D Sys SysIter U P Time LogStart JournalEnd (Orders z(proj2(States z Path Bound)))
(StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
refine(creation_after_query input ctxt s0 k sys (dec_clock z) out lower bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ op=>List.In(w2n op)packet_writers /\~160<=w2n op<=164)
D (fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Loc
Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live BankZ J Matched Bad _).
refine(creation_after_log start (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ op=>List.In(w2n op)packet_writers)
M0 Iter Arena (fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
Live BankZ (fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
exact(creation_after_readers input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo
D (path_mapped _ _ _ _ M0 Loop) Live Iter BankZ Arena Sponge
(fun en Eq=>proj2(proj2(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq))) Matched Bad Dispatch). }
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched (fun _ _ _ Ok=>Bad Ok)
(ex_intro _ j(conj W(or_introl Finish)))).
- intros(Loc & Links & Saved & Matched);apply Fail;apply readable_old.
exact(conj Loc(conj (mark_links_data x (dec_clock x) tx eq_refl eq_refl eq_refl Links)(conj Saved Matched))).
Qed.

(* For a post-CREATE loss, the failing handler itself must lose the
   readable packet, even when the dispatcher catches its exception. *)
Definition readable_launch_failure (start head:S) hi cut:Prop:=
exists x y,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\clock x<=hi /\
launch_head start x /\launch_head start y /\
readable_launcher bs tx msg fence first (dec_clock x) /\~readable_launcher bs tx msg fence first y /\
launch_handler (dec_clock x) y (readable_creation_only bs tx msg fence first).

Lemma readable_launch_at input ctxt s0 k sys lower kb head hi cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
(forall en,reached Qz1e.entry_call start frame_loop en ->cut<=clock en ->guest_arenas en) ->
past_meter head cut ->
(forall z,Qzf46.driver_prefix head z ->cut<clock z ->
transaction_fields_after_record z tx /\
log_ready z bs tx msg fence first /\Layout start kb z) ->
(forall z,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->cut<=clock z ->launch_head start z) ->
readable_writer_loss bs tx msg fence first head hi cut ->readable_launch_failure start head hi cut.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier Past (x & y & pc & op & u & Path & On & Run & Next & Low & Less & High & Old & Bad &
Pc & Fetch & Site & Call & End & Long & Bytes).
pose proof(Past x Path On ltac:(lia))as Pre.
pose proof(Past y (Qzf46.prefix_next head x y Path On Run) Next Low)as Post.
exists x,y;refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High
(conj Pre(conj Post(conj Old(conj Bad _))))))))))).
refine(readable_paid_step input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb x y
D Sys Route U P Time Floor Before After Key Arena Credit Earlier Path On Run Low Less Pre Post Old Bad _).
apply creation_boundary.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long _)))))).
clear - Bytes.
unfold creation_sstore_left,creation_sload_left,creation_tstore_left,creation_writers,packet_writers.
cbn[List.In]in Bytes|-*;lia.
Qed.

Lemma paid_launch_between input ctxt s0 k sys lower kb head x C G:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
(forall en,reached Qz1e.entry_call start frame_loop en ->clock x<=clock en ->guest_arenas en) ->past_meter head (clock x) ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
~readable_launcher bs tx msg fence first (dec_clock x) ->
mapped head ->readable_boundary bs tx msg fence first head (clock x) ->
(forall z,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->launch_head start z) ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)evm_key_name=Some(ValWord kb)) ->
(forall z,Qzf46.driver_prefix head z ->clock x<clock z ->
transaction_fields_after_record z tx /\log_ready z bs tx msg fence first /\Layout start kb z) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
(forall z,Qzf46.driver_prefix head z ->clock x<clock z ->
message_warm_order z msg /\record_storage_context (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first) ->
launch_loss start head (clock x) C G ->storage_key_order bs tx ->False.
Proof.
intros D start Root Sponge Arena MeterPast Path On Fail Map Boundary Past Sys Route U P Time Before After Key Kpl PL Stable Earlier SP Nib Storage (z & out & Pz & Guard & Run & Next & Bound & Less & Cz & Gz & Co & Go &
Hz & Ho & Meter & GoodZ & Facts & Handler & Ready & Bad).
intro Order.
enough(readable_launch_failure start head (clock out) (clock x))as Later.
{ destruct Later as(u & v & Tr & Enter & Step & _ & Low & Drop & _ & Pre & Post & Old & Lost & Launch).
exact(readable_creation_step input ctxt s0 k sys head (clock x) lower bs pl rows n bo arr tx log buf address msg fence first lo kb u v
D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Tr Enter Step Low Drop Pre Post Old Lost Order Launch). }
refine(readable_launch_at input ctxt s0 k sys lower kb head (clock out) (clock x) D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Past _).
refine(writer_loss_at bs tx msg fence first input ctxt s0 k sys head (clock x) (clock out) lower pl rows n bo arr log buf address lo kb
D Sys Route U P Time Sponge Before After Key Arena MeterPast Past Kpl PL Stable Earlier SP Nib Storage _).
refine(dispatch_loss_at bs tx msg fence first head (clock out) (clock x) Map Boundary input ctxt s0 k pl rows n bo arr log buf address lo D Root Sponge Arena MeterPast Past _).
refine(readable_loss_between bs tx msg fence first head out x
(Qzf46.prefix_next head z out Pz Guard Run) Path Bound On Ready _).
exact Fail.
Qed.

Definition cleanup_packet_loss (head:S) cut (C G:S->Prop):Prop:=
exists x y j,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\packet_loss_shape y /\Good(dec_clock x) /\~Good y /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\
cleanup_step(dec_clock x)y j /\readable_launcher bs tx msg fence first x.

Definition log_loss_between (head:S) cut (C G:S->Prop)(R:S->word 8->Prop):Prop:=
exists x y j,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\packet_loss_shape y /\Good(dec_clock x) /\~Good y /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\
((cleanup_step(dec_clock x)y j /\readable_launcher bs tx msg fence first x) \/ ~cleanup_step(dec_clock x)y j /\exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
R (dec_clock x) b /\
readable_launcher bs tx msg fence first (dec_clock x) /\
w2n b<>255 /\
~(w2n b=240 \/w2n b=245) /\
w2n b<>85 /\ w2n b<>84 /\ w2n b<>71 /\ (w2n b<>244 /\w2n b<>250) /\
~(w2n b=241 \/w2n b=242)).


Lemma loss_between input ctxt s0 k sys head lower bound cut final kb (G:S->Prop) R dst:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
reached Qz1e.entry_call start driver head ->lower<=bound ->bound<cut ->final<=cut ->past_meter head bound ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->bound<clock x ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\banked_buffer_head start x /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)) ->
(forall x,Qzf46.driver_prefix head x ->cut<=clock x ->Layout start kb x /\G x) ->
(forall x,Qzf46.driver_prefix head x ->cut<clock x ->Good x) ->
(forall x,G x ->transaction_fields_after_record x tx) ->
(forall v,G v ->message_warm_order v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+journal_bytes<=floor /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock v)) ->
(forall v,G v ->record_storage_context (dec_clock v) bs pl rows n bo arr tx log buf address msg fence first) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)evm_key_name=Some(ValWord kb)) ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->remaining_links head tx ->
creation_links (dec_clock(initial_frames head)) ->
saved_callers bs tx msg fence first (dec_clock(initial_frames head)) ->
storage_key_order bs tx ->
log_remaining bs pl rows n bo arr tx log buf address msg fence first lo head cut (Layout start kb) R ->
(forall z,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->cut<clock z ->
readable_launcher bs tx msg fence first z) /\
log_loss_between head final (Layout start kb) G R.
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Bound Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order (x & y & j & Trace & On & Iter & Next & End & Cx & Old & Bad & Rest).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(proj2(States x Trace ltac:(lia)))as Gx.
assert(TxOrder:transaction_fields_after_record (dec_clock x) tx)by exact(Orders x Gx).
destruct(States y (Qzf46.prefix_next head x y Trace On Iter) End)as(Cy & Gy).
pose proof(loss_shape bs pl rows n bo arr tx log buf address msg fence first lo start y kb Cy Bad)as Shape.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ready:forall pre,Qzf46.driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<clock pre ->readable_launcher bs tx msg fence first (dec_clock pre)).
{ intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(paid_mark_trace input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia) Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre
(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia)) Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey (path_mapped _ _ _ _ M At)
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) Paid Order)as(TraceLoss & Boundary).
refine(paid_launch_between input ctxt s0 k sys lower kb head pre (Layout start kb) G D At Sponge
(fun en PathEn BoundEn=>consumer_arenas start en frame_loop lower M (Qz450.declaration_base guestAst _ s0 D) U P eq_refl PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia)) TracePre OnPre Paid (path_mapped _ _ _ _ M At) Boundary
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) Sys Path U P Time Before After KeyGap Kpl PL StableKey
(fun z Pz BoundZ=>conj (Orders z (proj2(States z Pz ltac:(lia))))
(conj (proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia))))) SP Nib
(fun z Pz BoundZ=>conj (WarmOrd z (proj2(States z Pz ltac:(lia))))
(Storage z (proj2(States z Pz ltac:(lia))))) _ Order).
apply(launch_loss_at input ctxt s0 k lower head (clock pre) (Layout start kb) G D U P ltac:(lia) (path_mapped _ _ _ _ M At) At
(fun en PathEn BoundEn=>generic_arenas input ctxt s0 k lower en D U P PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))
(fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz (Separated & Banked & JointZ) OldZ.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head z Pz))as SL.
destruct(frame_loop_enter z GuardZ)as(wz & EnterZ & PosZ & ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+ exact(reached_launch_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
+ split.
* exact(reached_paid_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(meter_ranges z h (Credit z Pz GuardZ ltac:(lia)) Eq))).
* split.
-- exact(reached_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(successful_handler (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)
Order Before After). }
exact(getter_bridge_at (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss. }
split.
{ intros z Pz Onz Tz;exact(readable_same bs tx msg fence first (dec_clock z) z eq_refl (Ready z Pz Onz Tz)). }
pose proof(Ready x Trace On ltac:(lia))as ReadyAtLoss.
exists x,y,j;refine(conj Trace(conj On(conj Iter(conj Next(conj (N.le_trans _ _ _ Bound End)
(conj Cx(conj Gx(conj Cy(conj Gy(conj Shape(conj Old(conj Bad _)))))))))))).
destruct Rest as(W & [Clean|(NC & pc & b & Pc & Fetch & Other)]);split;try exact W;[|right;split;[exact NC|]].
{ left;split;[exact Clean|exact(readable_same bs tx msg fence first (dec_clock x) x eq_refl ReadyAtLoss)]. }
exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Other|]]].

assert(Loop:reached Qz1e.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Trace)).
destruct(frame_loop_enter x On)as(w & Guard & Pos & Cl).
assert(ReachedIter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard Pos Cl)).
pose proof(path_mapped _ _ _ _ M ReachedIter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)ReachedIter Iter W NC Pc)as Site.

destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Iter W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & Last & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)(reached_root _ _) Iter W NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Iter Call)as Tick.
destruct(Past x Trace On ltac:(lia))as(Sep0 & (e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) & Joint).
pose proof(consumer_arenas start x frame_loop lower M (Qz450.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(proj1(proj2(proj1 Xs)))as(base & cap & top & _ & _ & Top & TR & _).
assert(LayoutTick:Layout start kb (dec_clock x))by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.
set(Fail:=fun pre=>~quiet_prefix_ok(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
assert(Reject:forall pre,rejection_tail pre y ev ->Fail pre).
{ intros pre Tail Ok;apply Bad.
exact(reject_log_step (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack rec tail l kb Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill)))
LayoutTick Old Tail Ok).
}
assert(Catch:forall pre t z v exn,rejection_tail pre t ev ->mapped t ->state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,v) ->state_frame y=state_frame v ->Fail pre).
{ intros pre t z v exn Rt Mt Z Err CallErr Y Ok;apply Bad.
exact(protected_log_step (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack rec tail l kb Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill)))
LayoutTick Old
(after_refund_packet (dec_clock x) pre t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Rt
(caught_packet_tail (dec_clock x) t y z v ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After Mt Z Err CallErr Y)) Ok).
}
pose proof(proj1 Linked)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Trace))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Guard Pos Cl))as SysIter.
split;[exact ReadyAtLoss|].
split.
{ intro Kind.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Sub.
assert(Bal:bal_inv en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak en).
{ apply(bal_inv_frame en (dec_clock x) en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first aa ak eq_refl).
exact(conj Nest(conj(conj Xs(conj(CR ev rec tail(conj Ev(conj Cur Spill)))(fun _ _=>eq_refl)))
(conj(conj(proj1(proj1 Xs))Linked)Ix))). }
refine(destruct_packet_closed en u bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys lower D Sys Sub U P Time Sponge (conj (WarmOrd x Gx) TxOrder) Before After
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx)
root stack ev rec tail l aa ak Bal Fetch Call (readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss) _).
intro GoodU;exact(Bad(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last GoodU)). }
split.
{ intro Kind.
destruct(Past x Trace On ltac:(lia))as(SepX & BankX & LiveX).
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys SysIter Time Sponge KeyGap Before After Arena Cx SepX BankX LiveX
(Orders x Gx) ReadyAtLoss (proj1(proj1(Earlier x Trace ltac:(lia)))))as Setup.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite))as BoundSite.
refine(creation_terminal_at bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x)
(frame_call_state(before_selection(dec_clock x))pc) y (w2n b) input ctxt s0 k kb root stack ev rec tail l sys lower
D Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time (N.le_trans _ _ _ Time BoundSite) eq_refl Sponge Order KeyGap Mx Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill))) LayoutTick Old Bad _).
exact(creation_log_dispatch bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x)
(frame_call_state(before_selection(dec_clock x))pc) u y b pc sys input ctxt s0 k lower kb root stack ev rec tail l
D Site Sys SysIter Time eq_refl U P (N.le_trans _ _ _ Time BoundSite) Sponge Order ReadyAtLoss Mx Kind Fetch Call Last Setup LocalSite eq_refl
Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill))) LayoutTick Old Bad Shape). }
split.
{ intro Kind;apply Bad.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(Storage x Gx)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AddressBound).
destruct(PopState x Gx)as(cell & dir & floor & packet & stop & Len & Fit & LimitStop & Out & Arr & Low & State).
refine(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(readable_sstore_log input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M (Qz450.declaration_base guestAst _ s0 D) U P Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) Time
Nest (xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))
(proj1(meter_ranges x en (Credit x Trace On ltac:(lia)) eq_refl))
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint0)
SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path) PL Before After Out Arr Low KeyGap Kpl Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock x) en eq_refl State)
(StableKey _ _ (buffer_prefix_reached head x Trace))
AddressBound ltac:(lia) LimitStop
(readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss)
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)). }
split.
{ intro Kind;apply Bad.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(PopState x Gx)as(cell & dir & floor & packet & stop & _ & _ & _ & Out & Arr & Low & State).
refine(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(readable_sload_log input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M (Qz450.declaration_base guestAst _ s0 D) U P Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) Time
Nest (xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))
(proj1(meter_ranges x en (Credit x Trace On ltac:(lia)) eq_refl))
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint0)
SP Nib (ex_intro _ driver Path) PL Before After ltac:(lia) Arr ltac:(lia) KeyGap Kpl Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock x) en eq_refl State)
(StableKey _ _ (buffer_prefix_reached head x Trace))
(readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)). }
split.
{ intro Kind;apply Bad.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(SameRec:rec0=rec).
{ rewrite Cur in R';now injection R'. }
subst rec0.
refine(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
refine(readable_log_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb root stack ev rec tail l aa ak
D Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time Sponge _ Before After
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)
Nest (xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))
Lo (proj2(indexed_stack_transfer (dec_clock x) en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl (conj(proj1 Live) Ix)))
(proj2(linked_frame_transfer (dec_clock x) en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak eq_refl (conj(proj1 Live) Linked)))
Fetch Call (readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)).
apply(transaction_field_floor_frame (dec_clock x) en tx TxOrder);intros;reflexivity. }
split.
2:{ intro Op.
enough(funds_obstruction (dec_clock x) (frame_call_state(before_selection(dec_clock x))pc) y (w2n b))as Paid.
{ exact(located_funds_safe (dec_clock x) (frame_call_state(before_selection(dec_clock x))pc) y (w2n b)
(proj1(proj2 ReadyAtLoss))(proj1 ReadyAtLoss) Paid). }
pose proof(funds_dispatch (frame_call_state(before_selection(dec_clock x))pc) u y (w2n b) j' ev Fail Op Mx Fetch Call W' Last Reject Catch)as Dispatch.
destruct Dispatch as(h & t & r & Local & Entry & Run & Out & Cases).
exists ev,h,t,r;refine(conj Ev(conj Local(conj Entry(conj Run(conj _ _))))).
- destruct Out as[Val|(ex & z & E & Z & Lz & V)];[now left|right;exists ex,z,u;auto].
- assert(K:opcode_decl(w2n b)=guestFn_op_call \/opcode_decl(w2n b)=guestFn_op_callcode)
by(destruct Op as[->| ->];[now left|now right]).
pose proof(paid_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
h (opcode_decl(w2n b)) ev lower kb D Sys (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(reduce_paid_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
h (w2n b) ev Op Entry Arena (ex_intro _ aa(ex_intro _ ak Linked)) (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Local)) Before After Safe)as Reduce.
pose proof(paid_accounts_only (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (w2n b) ev lower D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Op (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Local))
Entry Arena (ex_intro _ aa(ex_intro _ ak Linked)) Ix)as Accounts.
pose proof(reduce_paid_getter (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl(w2n b)) ev lower kb D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Before After LayoutTick)as Get.
pose proof(no_paid_alive (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl(w2n b)) ev lower kb D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Before After LayoutTick)as NoAlive.
assert(Mh:mapped h)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Local)).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal globals Entry:globals h=globals(dec_clock x));exact Ev).
pose proof(readable_sender (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h (w2n b) ev D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Before After LayoutTick Op Mh Eh Entry Arena (ex_intro _ aa(ex_intro _ ak Linked)))as Sender.
pose proof(funds_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo start h)as Prefix.
assert(F:forall pre r0,evaluate(before_mark funds_mark(function_body(opcode_decl(w2n b))),h)=(r0,pre) ->
launch_flow r0 ->Fail pre ->
funds_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo h(opcode_decl(w2n b))ev /\
(remaining_links (dec_clock x) tx ->
paid_key_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo h(opcode_decl(w2n b))ev /\
~readable_target bs tx msg fence first (dec_clock x) ev)).
{ intros pre r0 Exec Flow Lost;split.
2:{ intros Links;enough(paid_key_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo h(opcode_decl(w2n b))ev)as KeyFailure
by(split;[exact KeyFailure|intro Key;exact(NoAlive(Sender (conj Ix(conj TxOrder Links)) Key KeyFailure))]).
apply Get;apply Accounts;apply Reduce.
refine(paid_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r0 ev root stack rec tail l kb K (reached_trans _ _ _ _ _ _ Site Local) Entry Exec Flow
Before After M Buf Arena Mx Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Safe
(conj Ix(conj TxOrder Links)) _).
intros(_ & _ & GoodPre);exact(Lost GoodPre). }
exact(Prefix pre _ r0 ev root stack rec tail l kb K (reached_trans _ _ _ _ _ _ Site Local) Entry Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Lost). }
destruct Cases as[(ex & Early & Err)|(target & pre & m & last & Cut & Exec & Data & Pm & Rm & Bind & Exit & Suffix)].
+ left;exact(F t _ Early eq_refl Err).
+ destruct Suffix as[Err|BadTail];[left;exact(F pre _ Exec Logic.I Err)|].
destruct(classic(Fail pre))as[Lost|Ok];[left;exact(F pre _ Exec Logic.I Lost)|right].
unfold Fail in Ok;apply NNPP in Ok.
enough(funds_transfer (opcode_decl(w2n b)) h t r ev)as Tr.
{ split;[exact Tr|exists pre;refine(conj Exec(conj Ok _))].
pose proof(paid_missing (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start kb _ h pre t r ev LayoutTick Exec Ok Tr)as Missing.
pose proof(readable_paid_missing (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k lower _ u kb _ h pre t r ev D U P Site Call ltac:(lia) Local K Mh Fr Eh LayoutTick Exec Ok Tr)as LostRows.
destruct(creation_site (dec_clock x) ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K0 & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K0(conj Unt(conj Lev _)));split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(proj1(proj1 Ok rec _ Fr Gap Cls Hand Cell))as Pass.
split;[exact Missing|intros Links Key];apply NoAlive;apply(Sender (conj Ix(conj TxOrder Links)) Key);apply Get;apply Accounts;apply Reduce.
refine(paid_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb K (reached_trans _ _ _ _ _ _ Site Local) Entry Exec Logic.I
Before After M Buf Arena Mx Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Safe _ _).
- exact(conj Ix(conj TxOrder Links)).
- intros(((Look & _) & Ord & Lk) & Saved & _);apply LostRows.
exact(conj Look(conj Ord(conj Lk
(located_readable_current_key (dec_clock x) h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr Entry (conj Ix(conj TxOrder Links)) Key Saved Pass)))). }
refine(funds_path_transfer input ctxt s0 k lower _ u _ h t r ev D U P Site Call ltac:(lia) K Mh Eh Local _ _).
* destruct Out as[(val & Vr & EndFrame)|(ex & z & Err & _)];[left|right;now exists ex].
exists val;exact(conj Vr(packet_loss_data y t(f_equal (@memory_globals _)EndFrame)Shape)).
* exists target,pre,m,last;exact(conj Cut(conj Exec(conj Data(conj Pm(conj Rm(conj Bind(conj Exit(or_intror BadTail)))))))). }
enough (~(w2n b=244 \/w2n b=250)) by tauto;intro Kind.
enough (quiet_loss start (frame_call_state(before_selection(dec_clock x))pc) y (w2n b)
(fun pre ev=>~quiet_prefix_ok(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo))as Loss.
{
apply(lookup_failure_impossible input ctxt s0 k sys (dec_clock x) (frame_call_state(before_selection(dec_clock x))pc) (w2n b) lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys
(reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time Sponge Order Arena Joint0).
apply(reduce_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
(frame_call_state(before_selection(dec_clock x))pc) (w2n b) lower kb D Sys
(reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time Sponge KeyGap After Order LayoutTick).
apply(reduce_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo start (frame_call_state(before_selection(dec_clock x))pc) (w2n b) Mx Before After).
exact(quiet_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start (frame_call_state(before_selection(dec_clock x))pc) y (w2n b) ev root stack rec tail l kb
Before After M Buf Arena Mx eq_refl Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Loss). }
refine(quiet_loss_dispatch input ctxt s0 k (frame_call_state(before_selection(dec_clock x))pc) u y (w2n b) j' ev rec lower (fun pre e=>~quiet_prefix_ok(dec_clock x)pre e bs pl rows n bo arr tx log buf address msg fence first lo) D U P ltac:(lia)
Ev Fr Gap (ex_intro _ top(conj Top TR)) Kind Site Mx Fetch Call W' Last Shape Reject Catch).
Qed.
End LogCases.
End Qz266a.

Module Qz266b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2512 Qz20b0 Qz266a Qz21b0 Qz21ad Qz205f Qz1f4d Qz8b7 Qz1b3 Qz1b4 Qz189a Qz133e Qzf46 Qzf Qz18 Qz2c Qz2ac Qz5.
Import Qz2515.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Section LogCases.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition packet_boundary (start x:S):Prop:=
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\
banked_buffer_head start x /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x).

Definition child_packet_loss (start head:S) cut (C G:S->Prop):Prop:=
exists x y,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\packet_loss_shape y /\Good(dec_clock x) /\~Good y /\
packet_boundary start x /\packet_boundary start y /\readable_launcher bs tx msg fence first x /\child_cleanup (dec_clock x) y.

Lemma cleanup_is_child start head cut lower C G:
mapped head ->lower<cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
cleanup_packet_loss bs pl rows n bo arr tx log buf address msg fence first lo head cut C G ->
child_packet_loss start head cut C G.
Proof.
intros M Bound Prior (x & y & j & Trace & On & Iter & Next & End & Cx & Gx & Cy & Gy & Shape & Old & Bad & Work & Clean & Ready).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_mapped _ _ _ _ M(buffer_prefix_reached head x Trace))as Mx.
exists x,y;do 12 (split;[assumption|]).
split;[exact(Prior x Trace On ltac:(lia))|].
split;[exact(Prior y (Qzf46.prefix_next head x y Trace On Iter) Next ltac:(lia))|].
split;[exact Ready|].
exact(continuing_cleanup (dec_clock x) y j Mx Iter Next Clean).
Qed.
End LogCases.
End Qz266b.

Module Qz266c.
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
Import Qz1c09 Qz1f4b Qz21aa Qz184b Qzd4 Qz4a Qzde Qz1376 Qz8b1 Qz487 Qz54 Qz1981 Qz5 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition suspended_loss (x:S) parent msg:Prop:=
parked_cache_overlap x parent msg \/
exists l,gas_cell x parent 88=panSem.Word l /\gas_cell x l 16=panSem.Word(n2w 1).

Lemma before_resume (x en u:S) parent previous msg:
epilogue_protected x en ->state_frame u=state_frame(switch_parent en parent previous) ->
(exists ws item,live_cache x ws item /\live_cache en ws item) ->
active_child u parent ->frame_record parent ->full_packet u parent previous ->
(parked_cache_overlap u parent msg \/ ~log_capacity_ok u) ->
suspended_loss x parent msg.
Proof.
intros (Keep & _) Frame (ws & item & Old & New) Active (Floor & Roof & _)
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Bad.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,scratchStart<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell u p i=gas_cell x p i).
{ intros p i H Bound;unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory u=memory en).
apply Keep;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slot:gas_cell x parent 88=panSem.Word l)by(rewrite <-High by lia;exact L).
destruct Bad as[(w & q & b & len & c & j & Live & Alloc & Rest)|Tiny].
- left;pose proof(switched_cache_identity en en u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
+ left;refine(relocated_back_five x u parent tab b len (eq_trans (eq_sym (High parent 136 ltac:(lia) ltac:(lia))) Tab) _ _ T).
* apply(High parent 136);lia.
* intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+ rewrite L in P;injection P as <-.
right;exists l,z;rewrite <-High by lia;rewrite <-High by lia;rewrite <-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite <-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
rewrite L in P;injection P as <-;exact Wide.
Qed.
End Qz266c.

Module Qz266d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz21f7 Qz21c2 Qz21f8 Qz22df Qz1f3a Qz1b65 Qz20b3 Qzf0c Qz54 Qz3d1 Qz3b9 Qzd4 Qz1874 Qz6f6 Qz2e5 Qzf46 Qz1b3 Qzf Qz1b4 Qz8b1.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz22e0 Qz266c.

Definition suspended_clear (x:S) msg:Prop:=
forall rec parent,parked_edge x rec parent ->~suspended_loss x parent msg.

Lemma suspended_root head n msg:reflected_potential 1 head=Some n ->
suspended_clear (initial_frames head) msg.
Proof.
intros Meter rec p(ev & top & tail & (A & B & Ch) & Edge).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(initial_frames head)e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.


(* The first damage to a suspended caller predates the cleanup that
   observed it. Both endpoints still satisfy the active packet invariant. *)
Definition suspended_transition head msg (cut:N) (Valid:S->Prop):Prop:=
exists a b r p,Qzf46.driver_prefix head a /\enters_loop frame_guard a=true /\
evaluate(frame_iteration,dec_clock a)=(None,b) /\enters_loop frame_guard b=true /\
cut<clock b /\Valid a /\Valid b /\suspended_clear a msg /\parked_edge b r p /\suspended_loss b p msg.

Lemma suspended_history head msg cut (Valid:S->Prop) n:
reflected_potential 1 head=Some n ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Valid x) ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
~suspended_clear x msg ->suspended_transition head msg cut Valid.
Proof.
intros Meter Prior x Trace;induction Trace as[|a b P IH On Iter];intros Next After Bad.
- exfalso;exact(Bad(suspended_root head n msg Meter)).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
destruct(classic(suspended_clear a msg))as[Clear|Lost].
+ assert(Fail:exists r p,parked_edge b r p /\suspended_loss b p msg).
{ apply NNPP;intro None;apply Bad;intros r p Edge Loss;apply None;exists r,p;auto. }
destruct Fail as(r & p & Edge & Loss).
exists a,b,r,p;refine(conj P(conj On(conj Iter(conj Next(conj After(conj _ (conj _ (conj Clear(conj Edge Loss))))))))).
* exact(Prior a P On ltac:(lia)).
* exact(Prior b (Qzf46.prefix_next head a b P On Iter) Next After).
+ exact(IH On ltac:(lia) Lost).
Qed.
End Qz266d.

Module Qz266e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf64 Qz229a Qz20b3 Qz22eb Qz182f Qz22e0 Qz22e1 Qz21f7 Qz2352 Qzf0c Qzd4 Qz4a Qz1376 Qz3d1 Qz378 Qz1374 Qz1b65 Qz54 Qz6f5 Qz3b9 Qz1596 Qz1375.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1c09 Qz21ab Qz21aa Qz20f6 Qz1f47 Qz1f31 Qz1f4a Qz1981 Qzf0d Qzc08 Qz159.
Import Qz2486 Qz2514 Qz266d Qz266c Qz205d.

Theorem suspended_carry (s t:S) ev top tail root stack r p bs pl tx msg fence first hp ws item next:
current_chain s ev top tail ->nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
List.In(r,p)(saved_pairs top tail) ->above_active_frame s t ev ->
reserved_chain s bs tx msg fence first ((ev,top)::tail) ->
readable_saved bs tx msg fence first s ->suspended_clear s msg ->
heap_ptr_at s hp ->live_cache s ws item ->cache_locations pl bs msg item ->
cache_carry hp item next ->live_cache t ws next ->
~suspended_loss t p msg.
Proof.
intros Cs N Full Edge Hi C Old Clear Ptr Live Loc Carry New.
assert(Park:parked_edge s r p)by(exists ev,top,tail;auto).
destruct(Old r p Park)as((_ & _ & Log) & _).
destruct(saved_position root stack ev top tail r p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof(Full p prev I)as Pk.
assert(Single:reserved_chain s bs tx msg fence first [(p,prev)]).
{ destruct C as(owns & T & R);exists owns;split;[exact T|].
intros q v [Eq|[]];injection Eq as <- <-;apply R with (r:=prev);now right. }
intros[Bad|(l & L & Tiny)].
- refine(cache_carry_packet s t bs pl tx msg fence first p prev [] hp ws item next Ptr Single Log Live Loc _
Carry New (parked_allocations_high s t ev p prev Hi Fr Gap Pk) Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & D & E & F) & (v & data & count & max & V & _ & _ & Room & _) & Lower & Above & _).
specialize(Above v V).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->gas_cell t q i=gas_cell s q i).
{ intros q i H End;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as <-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.

Import Qz1be6 Qz8b1.

Definition cache_step (s t:S) pl bs msg:Prop:=
exists hp ws item next,heap_ptr_at s hp /\live_cache s ws item /\cache_locations pl bs msg item /\
cache_carry hp item next /\live_cache t ws next.

Definition suspended_writer (s t:S) pl bs msg r p:Prop:=
~parked_edge s r p \/
(exists ev,active_child s ev /\~above_active_frame s t ev) \/ ~cache_step s t pl bs msg.

Theorem first_suspended_writer (start s t:S) r p bs pl tx msg fence first:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->suspended_loss t p msg ->suspended_writer s t pl bs msg r p.
Proof.
intros (((e & top & stack0 & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain) Read Clear Loss.
destruct(classic(parked_edge s r p))as[(ev & rec & tail & Cs & Edge)|No];[right|now left].
destruct(classic(above_active_frame s t e))as[Hi|Bad];[right|left;exists e;auto].
intros(hp & ws & item & next & Ptr & Live & Loc & Carry & New).
pose proof Cs as(A & B & Ch);unfold active_child in Act;rewrite Act in A;injection A as <-.
rewrite Cur in B;injection B as <-.
pose proof(chain_determined s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(Full e top tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
exact(suspended_carry s t e top tail root stack r p bs pl tx msg fence first hp ws item next Cs N Tf Edge Hi
(Chain e top tail Cs) Read Clear Ptr Live Loc Carry New Loss).
Qed.
End Qz266e.

Module Qz266f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2366 Qz21bc Qz2193 Qz1c09 Qz21de Qz20c3 Qz21bf Qz2617 Qz2638 Qz181e Qz21ae Qz21ab Qz2593 Qz21ad Qz235a Qz2092 Qz1bf4 Qz2060 Qz205f Qz2228 Qz21a1 Qz24d7 Qz2587 Qz2515 Qz25f1 Qz2599 Qz2539 Qz25a7 Qz259b Qz25a4 Qz21e9 Qz259f Qz2557 Qz22e5 Qz259d Qz2555 Qz22d6 Qz255b Qz1f39 Qz21a8 Qz266e Qz246f Qz1f4d Qz8b7 Qzd4 Qz3 Qz450 Qz138d Qz3c9 Qz1893 Qz189e Qz189f Qz44f Qzd7b Qz1a9 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz18 Qz2c Qz136c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Lemma scan_exclude (x t:S) j pl bs msg (R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
~cache_step x t pl bs msg ->
saved_pending s t j R ->
(forall en u op,state_frame en=state_frame s ->clock en<=clock s ->reached frame_iteration s frame_dispatch_call en ->
R en op ->test(w2n op) ->eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->cache_step en u pl bs msg) ->
saved_pending s t j (fun en op=>R en op /\~test(w2n op)).
Proof.
intros s Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)] Step;[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;change(cache_step x (state_frame t) pl bs msg);rewrite End.
exact(Step en u op eq_refl (N.le_refl _) Site Other Test Fetch Call).
Qed.

Theorem scan_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\copy_ready s)) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
cache_step s t pl bs msg.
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
assert(Both:Qz189f.xinv ev rec tail l t /\observed_equal s t ev rec /\live_cache t ws item).
{ destruct Kind as[Kind|(-> & Copy)].
- destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(balance_dispatch_placed input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))).
- destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(extcopy_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))). }
destruct Both as(Xt & Obs & Late).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem scan_after_accounts input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
metered_head x ->~cache_step x t pl bs msg ->
saved_pending s t j log_writer_filter ->saved_pending s t j saved_extcopy_left.
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Fuel Bad Pending.
assert(Step:forall en u op,state_frame en=state_frame s ->clock en<=clock s ->
reached frame_iteration s frame_dispatch_call en ->
((op=49 \/op=63 \/op=59) \/op=60) ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->cache_step en u pl bs msg).
{ intros en u op Eq Clock Site Kind Fetch Call.
assert(Cut:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_account_dispatch input ctxt s0 k sys en u op lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D _ Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After Key
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Cut Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) Fetch Call).
destruct Kind as[K|K];[now left|right;exact(conj K(proj1(meter_ranges x en Fuel Eq)))]. }
refine(scan_exclude x t j pl bs msg saved_accounts_left (fun v=>v=60) Bad _ _).
- refine(scan_exclude x t j pl bs msg log_writer_filter (fun v=>v=49 \/v=63 \/v=59) Bad Pending _).
intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_introl Kind)).
- intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_intror Kind)).
Qed.

Theorem scan_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
cache_step s t pl bs msg.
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
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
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
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(O:owned_packet_cell s ev (ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w /\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _
D M Base Root Site Cut U P After Fr Gap Lo (proj1 Live) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell)as((ws & item & Old & Late) & _).
destruct Layout as(w & z & _ & _ & _ & _ & Loc & (Cache & _) & _).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem scan_after_tstore input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->~cache_step x t pl bs msg ->
saved_pending s t j saved_extcopy_left ->saved_pending s t j saved_tstore_left.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Bad Pending.
refine(scan_exclude x t j pl bs msg saved_extcopy_left (fun v=>v=93) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After _ _ Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call).
- change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.

Theorem scan_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold active_child in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(saved_copy_clear ev rec a \/copy_clear ev rec a) ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->
call_records s t tx msg /\bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _ (or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(reserved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & ((Xt & _) & Obs) & _).
pose proof(proj1(readable_self_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo L0 ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.

Theorem scan_after_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record x tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->~cache_step x t pl bs msg ->
saved_pending s t j saved_tstore_left ->saved_pending s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Bad Pending.
refine(scan_exclude x t j pl bs msg saved_tstore_left (fun v=>v=71) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read)).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.

Theorem scan_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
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
destruct(readable_destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & Keep).
destruct(readable_destruct_message_records input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as((Msg & Mark) & _ & Slot & High).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
pose proof(destruct_layout_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Fetch Call)as Step.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w & row & _ & _ & _ & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row (proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj (proj1 Original)(conj Position(conj _ (proj1 PostCache))))).
intros F Away _;exact Away.
Qed.

Theorem scan_after_destruct input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->readable_launcher bs tx msg fence first s ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_log_left ->saved_pending s t j saved_destruct_left.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;change(cache_step x (state_frame t) pl bs msg);rewrite End.
refine(scan_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx s en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (readable_same bs tx msg fence first s en eq_refl Ready)).
Qed.
End Qz266f.

Module Qz2670.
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
Import Qz266b Qz21ae Qz21ac Qz20b5 Qz21ad Qz184b Qzd4 Qz464 Qzf2 Qz4a Qz8c Qz3d1 Qz8b1 Qz54 Qz5 Qz202e Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The suspended parent is in the separated tail. Meet the two row
   witnesses before the epilogue, without choosing a global list. *)
Lemma cleanup_parent_rows (start x ep:S) bs pl rows n bo arr tx log buf address msg fence first lo:
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
log_packet_head (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo ->
eval ep kind_test=Some(ValWord(n2w 0)) ->epilogue_protected x ep ->
exists child rec parent prev kind message rest,
current_chain x child rec ((parent,prev)::rest) /\frame_link x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell ep rec 16=panSem.Word kind /\
joint_log_rows x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((_ & _ & Sep) & (child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf) & _) Good Test Protection.
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold active_child in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Cs:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->gas_cell ep rec i=gas_cell x rec i).
{ intros i L;unfold gas_cell;apply Hi;change(w2n heap_limit)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia. }
assert(Nz:gas_cell x rec 16<>panSem.Word(n2w 0)).
{ unfold kind_test in Test;cbn[eval]in Test.
destruct(eval ep (gas_load(strlit "cur_cont")16)) as [[[tag]| | ]|] eqn:L;try discriminate Test.
pose proof(read_cell_word _ _ _ _ (gas_address_eval ep _ rec 16 Cs) L)as E.
change(gas_cell ep rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(parked_link_parent2 x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).

pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) x eq_refl Good)as((_ & Active) & _).
assert(Chain:current_chain x child rec ((parent,prev)::rest))by exact(conj Act(conj Cur Ch)).
exists child,rec,parent,prev,kind,message,rest.
refine(conj Chain(conj Link(conj Nk(conj Gap(conj Cs(conj _ _)))))).
- rewrite R by lia;exact(proj1(proj2(proj2 Link))).
- exact(joint_log_from_packets x bs pl rows n bo arr tx log buf address msg fence first lo child parent
(Active child Act)(Sep child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
End Qz2670.

Module Qz2671.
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
Import Qz266b Qz2670 Qz1736 Qz21ae Qz20b5 Qz21ad Qz182c Qz182f Qz184b Qz1f39 Qz21a8 Qz21ea Qzd4 Qz464 Qz1bc Qzf2 Qz3d1 Qzd52 Qz18 Qz54 Qz5.
Import Qz1c09 Qz55.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem cleanup_epilogue (x mid ep en:S):
mapped x ->G x ->Layout x ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
log_packet_head (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame mid=state_frame(dec_clock x) ->evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
mapped en /\G en /\Layout en /\epilogue_protected x en /\preserves_reservations x en bs tx msg fence first /\
(exists ws item,live_cache x ws item /\live_cache en ws item) /\
exists child rec parent prev kind message rest,
current_chain x child rec ((parent,prev)::rest) /\frame_link x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell en rec 16=panSem.Word kind /\
joint_log_rows x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros M Gx Cx Boundary Good Fit Before After Low Addr X Epi Test Same.
change(state_frame mid=state_frame x)in X.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));rewrite X;exact M).
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo x).
{ destruct(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) x eq_refl Good)as((_ & Active) & _).
destruct Boundary as(_ & (ev & rec & _ & _ & _ & ((Ev & _) & _) & _) & _).
destruct(Active ev Ev)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x mid X L)
Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(storage_epilogue start mid ep bs pl rows n bo arr tx log buf address msg fence first lo kb
Mid Low Before After Addr Epi High Pass Pres
(storage_layout_frame start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After X Cx))as(Ce & ws & item & Old & New & Loc).
pose proof(epilogue_trans x mid ep (epilogue_frame x mid X) High)as H.
split;[change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)|].
split;[exact(storage_layout_frame start ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Same Ce)|].
split;[exact(epilogue_trans x ep en H(epilogue_frame ep en Same))|].
split;[exact(preserve_reservations_trans x ep en bs tx msg fence first
(preserve_reservations_trans x mid ep bs tx msg fence first (preserve_reservations_frame x mid bs tx msg fence first X) Pres)
(preserve_reservations_frame ep en bs tx msg fence first Same))|].
split.
{ exists ws,item;split.
- change(live_cache (state_frame x) ws item);rewrite <-X;exact Old.
- change(live_cache (state_frame en) ws item);rewrite Same;exact New. }
destruct(cleanup_parent_rows start x ep bs pl rows n bo arr tx log buf address msg fence first lo Boundary Good Test H)
as(c & r & p & prev & kind & m & rest & Chain & Link & Nk & Ahead & Cur & Tag & Rows).
exists c,r,p,prev,kind,m,rest;refine(conj Chain(conj Link(conj Nk(conj Ahead(conj _ (conj _ Rows)))))).
- now rewrite(f_equal (@globals 64 _) Same:globals en=globals ep).
- change(gas_cell(state_frame en)r 16=panSem.Word kind);rewrite Same;exact Tag.
Qed.
End Cleanup.
End Qz2671.

Module Qz2672.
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
Import Qz266b Qz21ae Qz21ad Qz182c Qz184b Qz1f39 Qzd4 Qz1 Qz1899 Qz325 Qz148 Qzf2 Qz4a Qz3d1 Qz8b1 Qz18 Qz204f Qz487 Qz1374 Qz81 Qz54 Qz5 Qz4f.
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
Local Abbreviation body:=(Qz325.finish_body).

Lemma protected_continuation x en child rec tail parent prev kind message:
Boundary x ->epilogue_protected x en ->
current_chain x child rec tail ->frame_link x rec parent prev kind message ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) /\
frame_link en rec parent prev kind message.
Proof.
intros(_ & (ev & r & fs & root & stack & Live & Nest & _) & _) (High & Keys & _) (Ev & Cur & _) (A & B & C & D).
pose proof(proj1 Live)as(Act & Rc & _);unfold active_child in Act.
rewrite Ev in Act;injection Act as <-;rewrite Cur in Rc;injection Rc as <-.
destruct(nested_frame_geometry _ _ _ Nest)as(((_ & Roof & _) & Gap & _) & _).
pose proof(executing_stack_floor x child rec Live)as Low.
change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=96 ->gas_cell en rec i=gas_cell x rec i).
{ intros i I;apply High;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[rewrite Keys by(cbn;tauto);exact Ev|].
unfold frame_link;rewrite High by exact Low;rewrite !Copy by lia;auto.
Qed.



End Cleanup.
End Qz2672.

Module Qz2673.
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
Import Qz1833 Qz2011 Qz1736 Qz2060 Qz205f Qz182c Qz204b Qz2515 Qz182f Qz184b Qz1838 Qz1f4d Qzd4 Qz464 Qz1bc Qzd52 Qz133e Qz18 Qz54 Qzf0d Qz5.
Import Qz2672 Qz2012 Qz200f Qzd65 Qz8b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem cleanup_entry (pre x ep en:S):
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
(beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en /\
forall rec parent,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)) \/
exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\gas_cell en ptr 16=panSem.Word(n2w 2).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:saved_head_fields bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96)).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields rec parent (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))as((L & O & R) & _).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
destruct(parked_message bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed
(saved_head_restore bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96) Lx Saved))
as[(Entry & Back)|(ptr & Cur & Tag)];[|right;exists ptr;auto].
left;split;[exact Entry|].
intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child & prev & rest & Chain) & Preserved).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(packet_replay x ep en parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)
M ltac:(lia) Addr Low Reg Before After Epi Same (pass_end x ep en log Same Pass) Preserved
(All child rec _ Chain parent prev(or_introl eq_refl))).

Qed.
End Entry.
End Qz2673.

Module Qz2674.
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
Import Qz1833 Qz2011 Qz1736 Qz2060 Qz205f Qz2012 Qz182c Qz204b Qz2540 Qz2515 Qz182f Qz184b Qz1838 Qz1f4d Qz8b7 Qz464 Qz1bc Qzd52 Qz133e Qz18 Qz54 Qzf0d Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem cleanup_parked (pre x ep en:S):
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:parked_return_fields bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Chain Link.
destruct(Fields rec parent (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))as((L & O & R) & _).
refine(conj L(conj O(conj R _)));intros b len Seg;left.
exact(packet_journal x parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first (w2n packet+96) b len (All child rec _ Chain parent prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
exact(parked_return bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed Saved).
Qed.
End Entry.
End Qz2674.

Module Qz2675.
Import asm.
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
Import Qz21fb Qz2548 Qz8b7 Qzd4 Qz492 Qz713 Qz1317 Qz131b Qz2b4 Qzde Qz131f Qz1305 Qz477 Qz1323 Qz18 Qz1326 Qz494 Qze67 Qz48c Qz1327 Qz1b6a Qz5 Qz1577 Qz159 Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Result.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Lemma retdata_early (s t:S) ev rec:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Ix))as(h & o & f & w & L).
pose proof(proj1 L)as Layout;pose proof Layout as(H & _ & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
intros a Early.
assert(Bound:w2n a+8<=w2n hp)by lia.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply scratch_frame_slot_disjoint;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n heap_limit)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a (or_introl Bound) Sep).
Qed.

Theorem result_early (s t:S) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
pose proof(message_result_target s t p ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q M Fr Ix Zero Run Flow)as High.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
intros a Early;rewrite (Keep a).
- exact(retdata_early s u ev rec M Fr Ix Zero SetData a Early).
- destruct(proj1(proj1(proj2 Iu)))as(h & o & f & w & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;lia.
Qed.
End Result.
End Qz2675.

Module Qz2676.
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
Import Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qzef6 Qzf0c Qz48b Qz3 Qz1 Qzf18 Qzde Qz18 Qz48c Qz1b41 Qz10 Qz5 Qz670 Qzc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma rollback_cache_word {F}(s t:state 64 F) child bound account storage ws item kb bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall b len a,cache_regions ws item b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call C b len a Seg Within.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(Entry:cache_prefix en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(child_access_rows_frame s en bound child account storage eq_refl Access)as Ra.
pose (O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)en)as(k & Debit).
destruct(owned_access_rollback en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)
as(_ & Own & Keep & _).
exact(Keep b len a (or_intror Seg) Within).
Qed.
End Qz2676.

Module Qz2677.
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
Import Qz1959 Qz266b Qz182c Qz184b Qz2548 Qz25a9 Qz1f45 Qz1f46 Qz8b7 Qzf0c Qzd4 Qz492 Qz1333 Qz1 Qz131b Qz2b4 Qz2b2 Qz4a Qzde Qz1376 Qz3d1 Qz8b1 Qz127b Qz1305 Qz133e Qz18 Qz494 Qz48c Qz10 Qz1364 Qz1981 Qz5 Qzc Qz134d Qz486 Qz86b Qz1347 Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma switched_return_bank (start x en u:S) child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo:
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,prev)::rest) ->epilogue_protected x en ->
memory u=memory en ->frame_record parent ->return_bank u parent prev.
Proof.
intros Bx Chain H Mem Fr.
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1(proj1(proj1(proj1 Bx)))) Chain)as Bk.
destruct(proj1(suspended_bank_exact x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
apply(return_bank_frame x u parent prev).
- intros i J;unfold gas_cell;rewrite Mem;apply(proj1 H).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- split;[exact Room|].
intros b c H1 H2;rewrite B in H1;rewrite K in H2;injection H1 as <-;injection H2 as <-;exact Side.
Qed.

Theorem failed_arm_result_entry (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
exists a c,evaluate(rollback_child_call,u)=(None,a) /\evaluate(failed_accounting,a)=(None,c) /\
evaluate(failed_message_result,c)=(r,t) /\mapped c /\return_bank c parent previous /\
indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first /\
gas_cell c parent 216=Word(n2w 0).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow.
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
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
exists a,c;exact(conj Roll(conj Account(conj End(conj Mc(conj Bc(conj Ic FC)))))).
Qed.

Theorem returned_arm_result_entry (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->gas_cell u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(returned_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists c,evaluate(incorporate_success_call,u)=(None,c) /\evaluate(cleanup_result,c)=(o,v) /\
mapped c /\return_bank c parent previous /\
indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first /\
gas_cell c parent 216=Word(n2w 0).
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
unfold returned_message_arm in Arm.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
exists c;exact(conj Succ(conj Tail(conj(mapped_preserved _ _ _ _ Succ Mu)(conj Bc(conj Ic ZeroC))))).
Qed.
End Qz2677.

Module Qz2678.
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
Import Qz1c09 Qz266b Qz2675 Qz2676 Qz21ab Qz182c Qz204b Qz184b Qz2677 Qz25ad Qz1f39 Qz21a9 Qz1f46 Qz21f1 Qz107e Qz8b7 Qzef6 Qzf0c Qzd4 Qz1 Qz131b Qz2b4 Qzf2 Qz1376 Qz3d1 Qz8b1 Qz127b Qz1305 Qzd52 Qz1323 Qz18 Qz1311 Qz487 Qz494 Qze67 Qz48c Qz1364 Qz54 Qz1576 Qz6f5 Qz1981 Qz5 Qz670 Qz1314 Qzdde Qz12c1 Qz159 Qzebc.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem message_descriptor (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(o=None ->selected_output_range v scratchStart(w2n previous)) /\
forall ws item,live_cache s ws item ->
forall base len q,cache_regions ws item base len ->contained_word base len q ->w2n q+8<=w2n bs ->
memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Fence Pl Bo Frame Ch Which Arm Flow Layout Off Size.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
pose proof(storage_switch start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
split.
{ intro E;subst o.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
exact(saved_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Act Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
intros ws item Cache base len q Region Within Bound.
destruct Which as[->| ->].
- destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
rewrite (result_early bs pl rows n bo arr tx log builder msg fence first c v failed_message_result parent previous o
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
assert(Ac:active_child a parent).
{ unfold active_child;rewrite <-(failed_accounting_key a c None _ (proj1 Ma) Account);exact(proj1(proj1 Ic)). }
rewrite(failed_accounting_frame a c parent None (proj1 Ma) Ac Account q).
2:{ intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|].
destruct(proj1(proj1(proj1 Joint)))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max;lia. }
destruct Joint as(_ & (ev & rec0 & aa & ak & Fc & _ & _ & (Ev & _) & _ & (limit & Rows) & Links) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:child_access_rows u limit child aa ak).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u limit aa Mem Dom Byte Ra)(conj(truncate_row_data s u limit ak Mem Dom Byte Rb)Sep)))))). }
destruct Lu as(w & row & _ & _ & _ & _ & _ & Prefix & _).
assert(Cu0:live_cache u ws item).
{ destruct Cache as(h & H & Alg & Max & Floor0 & Ready).
exists h;split;[unfold heap_ptr_at;rewrite Keys by(right;now left);exact H|].
refine(conj Alg(conj Max(conj Floor0 _))).
refine(cache_regions_frame s u h h ws item Ready (N.le_refl _) _ Dom Byte _).
- rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros;rewrite Mem;reflexivity. }
destruct(live_cache_unique u ws item w row Cu0(proj1 Prefix))as(-> & ->).
rewrite <-Mem.
exact(rollback_cache_word u a child limit aa ak ws item kb bs pl rows n bo arr tx log builder msg fence first
Mu Ch Fc Ru (child_message_links_frame s u child msg Mem Links) Roll Prefix base len q Region Within).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
rewrite(result_early bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
rewrite <-Mem.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
apply(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu hp old fresh warm
(conj (proj1 L)(proj2 Iu)) Succ).
left;right;lia.
Qed.
End Return.
End Qz2678.

Module Qz2679.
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

Import Qz492 Qz17c Qz1 Qz3e4 Qz148 Qz2b4 Qz2b2 Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qz48a Qz18 Qz494 Qz48c Qz81 Qz5 Qz489 Qz1314 Qz17a Qzf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (base:S)(parent prev cell:word 64).
Context (Gap:w2n prev+104<=w2n parent)(Limit:w2n cell+8<=scratchStart).
Let Good:=fun s:S=>memory s cell=memory base cell.
Lemma descriptor_copy(s t:S):
frame_record parent ->mapped s ->(w2n parent)+32<dimword 64 ->selected_output_range s scratchStart (w2n prev) ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart (w2n prev)(proj1 M) ltac:(lia) Range Run)as K.
unfold Good in *;rewrite K by(now left);exact Gi.
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma descriptor_release(s t:S) r:
mapped s ->frame_record parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(cleanup_release,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
unfold Good in *;rewrite HK by lia;exact Gi.
Qed.
Lemma descriptor_before_release root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart (w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(descriptor_copy u t Fr
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.

Theorem descriptor_message_dispatch root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->active_child s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>descriptor_before_release root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(descriptor_release u t _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.

End Dispatch.
End Qz2679.

Module Qz267a.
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
Import Qz1ef9 Qz1c09 Qz21ab Qz1f39 Qz266e Qzd4 Qz17c Qz4a Qz1b3 Qz18 Qzed2 Qze96 Qz5 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if the witness table has grown, only its descriptor is needed
   to compare the array extents of two independently valid layouts. *)
Definition descriptor_change (x y:S) ws tab:Prop:=
gas_cell y ws 32<>gas_cell x ws 32 \/
exists i,List.In i [0;8;32;40;48;80] /\gas_cell y tab i<>gas_cell x tab i.

Lemma descriptor_same (x y:S) ws item next:
live_cache x ws item ->live_cache y ws next ->
~descriptor_change x y ws (table_address item) ->item=next.
Proof.
intros(top & _ & _ & _ & _ & K & (_ & P) & _ & _ & B' & W' & S' & T')
(stop & _ & _ & _ & _ & Key & (_ & Slot) & _ & _ & B & W & St & T) No.
assert(Same:table_address next=table_address item).
{ assert(E:gas_cell y ws 32=gas_cell x ws 32)by(apply NNPP;intro N;apply No;now left).
rewrite P,Slot in E;now injection E. }
assert(Keep:forall i,List.In i [0;8;32;40;48;80] ->
read_table_word y (table_address item) i=read_table_word x (table_address item) i).
{ intros i I;unfold read_table_word;f_equal;apply NNPP;intro N;apply No;right;exists i;auto. }
pose proof(read_reusable_instance x top item
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))))as X.
pose proof(read_reusable_instance y stop next
(conj B(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;unfold read_table_instance in Y;repeat rewrite Keep in Y by(cbn;tauto).
exact(eq_trans(eq_sym X)Y).
Qed.

Definition cache_header_write (x y:S)(pl bs:word 64):Prop:=
exists ws item,live_cache x ws item /\w2n pl+64<=w2n ws /\
w2n ws+40<=w2n(table_address item) /\w2n(table_address item)+88<=w2n bs /\
descriptor_change x y ws (table_address item).

Lemma pop_header_write (start x y en z:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(exists w q,live_cache x w q /\live_cache en w q) ->
(forall a,w2n a+8<=w2n bs ->memory y a=memory z a) ->
~cache_step x y pl bs msg ->cache_header_write en z pl bs.
Proof.
intros M Run (ws & item & _ & _ & PW & Placed & Loc & (Cache & _) & _)
(w & next & _ & _ & _ & _ & _ & (New & _) & _) (w0 & q & Before & Entry) Tail Fail.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock x) (proj1 M) eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in At;rewrite Id in At;injection At as ->.
destruct(live_cache_unique x ws item w0 q Cache Before)as(-> & ->).
exists ws,item;refine(conj Entry(conj PW(conj Base(conj End _)))).
apply NNPP;intro No.
assert(Changed:descriptor_change en y ws (table_address item)).
{ apply NNPP;intro Same;apply Fail.
pose proof(descriptor_same en y ws item next Entry New Same)as E;subst next.
exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
apply No.
assert(Keep:forall b i,w2n b+i+8<=w2n bs ->gas_cell y b i=gas_cell z b i).
{ intros b i Bound;unfold gas_cell;apply Tail;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
destruct Changed as[Slot|(i & I & Diff)].
- left;rewrite <-Keep by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite <-Keep by(cbn in I;lia);exact Diff.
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz1c09 Qz266b Qz2678 Qz2679 Qz182c Qz204b Qz184b Qz1f39 Qz267a Qz8b7 Qzd4 Qz325 Qzf2 Qz4a Qz3d1 Qz8b1 Qzd52 Qz18 Qz204f Qz5 Qz670 Qzc08.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem ordinary_descriptor_safe (start head x s t:S) child rec parent previous kind message rest result cell dir floor packet stop kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
kind<>n2w 2 ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz325.finish_body,s)=(Some result,t) ->
~cache_header_write s t pl bs.
Proof.
intros builder G Bx Chain Prot Before After M Gs Entry Act Cur Link Ahead Fence Pl Bo Layout Kind Flow Run
(ws & item & Cache & Early & Base & EndTab & Damage).
pose proof Entry as(Joint & c & r & par & prev & kind0 & m & Stack & Lk & _ & Above & Saved & Fr & Low & Gap & _).
pose proof Stack as(Ev0 & Rc & _);unfold active_child in Ev0;rewrite Act in Ev0;injection Ev0 as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(Pa & Pr & _).
pose proof Lk as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK Cur Act Link Kind Run)
as(u & last & At & Ev & Rc & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n bs<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Keep:forall b len q,cache_regions ws item b len ->contained_word b len q ->w2n q+8<=w2n bs ->
memory t q=memory s q).
{ intros b len q Region Within Bound.
rewrite <-(f_equal memory End:memory last=memory t).
refine(descriptor_message_dispatch s parent previous q Gap ltac:(lia) Qz325.finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia) _ Flow Dispatch).
intros p v o Which Site Arm Good.
destruct(message_descriptor bs pl rows n bo arr tx log buf address msg fence first lo
start head x s u v child rec parent previous kind message rest p o cell dir floor packet stop kb
Bx Chain Prot Before After M Gs Entry Act Cur Link Ahead Fence Pl Bo Frame Ch Which Arm Good Layout Off Size)as(Range & Words).
exact(conj(Words ws item Cache b len q Region Within Bound)Range). }
destruct Damage as[Bad|(i & I & Bad)];apply Bad;unfold gas_cell.
- refine(Keep ws 40 _ (or_introl(conj eq_refl eq_refl)) _ _);
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- refine(Keep (table_address item) 88 _ (or_intror(or_introl(conj eq_refl eq_refl))) _ _);
unfold contained_word;cbn in I;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Return.
End Qz267b.

Module Qz267c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz2342 Qz2542 Qz233e Qz2543 Qz2544 Qz2341 Qz1833 Qz1736 Qz182c Qz21ea Qz8b7 Qzd4 Qz3 Qz1 Qz1e83 Qz2340 Qz499 Qz493 Qz467 Qz325 Qzde Qz8b1 Qz2dd Qz1466 Qzd52 Qz18 Qz81 Qz54 Qzed2 Qze97 Qz5 Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Import Parameters.
Lemma replay_early {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:
@beacon_live F bs pl rows n bo arr tx log buf address msg fence first lo x ->
group_pass x y log ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a.
Proof.
intros (prior & Rx & Floor) Pass a Low High.
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn & L & State).
pose proof State as(_ & _ & _ & _ & Rt & _).
pose proof State as(_ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each & _).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).

assert(Clear:forall top r,heap_ptr_at x top ->reusable_instance_ready x top r ->
registered_storage_table prior(table_address r) ->forall c k,instance_segments r c k ->segment_apart early span c k).
{ intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(reusable_address_unique x h top q r Q Ready A);subst q.
exact(Away _ _ _ _ E Seg). }
refine(proj1(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns early span Rx Rt E Pass Clear) a _).
unfold contained_word,early,span;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Theorem caught_deposit_early(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
w2n bs<=scratchStart ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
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
intros Bound a L H.
rewrite(recovery_low u t child Fr Change a ltac:(lia)).
rewrite(replay_early h u bs pl rows n bo arr tx log buf address msg fence first _ Lh Pass a L H).
exact(recovery_low s h child Fr Fee a ltac:(lia)).
Qed.
Theorem deposit_early (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
w2n bs<=scratchStart ->
returned_deposit s en mid child message \/
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory en a).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Bound.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(creation_failed_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as(_ & _ & _ & _ & Pass).
exact(replay_early en mid bs pl rows n bo arr tx log buf address msg fence first _ Le Pass). }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_early en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Bound).
Qed.
End Handler.
End Qz267c.

Module Qz267d.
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

Import Qz2679 Qzd4 Qzd2 Qz17c Qz1 Qz495 Qz3e4 Qz148 Qz2b4 Qzde Qz8b1 Qz48a Qz18 Qz48c Qz54 Qz5 Qzf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (base:S)(parent prev q:word 64).
Context (Gap:w2n prev+104<=w2n parent)(Limit:w2n q+8<=scratchStart).
Let Good:=fun s:S=>memory s q=memory base q.
Lemma failed_descriptor_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->Good u) ->
evaluate(dispatch_before_release,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
let other:=eval cbv delta [dispatch_before_release finish_dispatch] iota beta zeta in (match dispatch_before_release with If _ _ b=>b|_=>panLang.Skip end) in change(evaluate(If create_dispatch_guard create_dispatch other,s)=(o,t)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(evaluate(create_dispatch,s)=(o,t)) in Body;rewrite(proj1 create_choice_shape) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
change(eval s(Var Global(strlit "evm_empty"))) with (FLOOKUP(globals s)(strlit "evm_empty")) in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals (locals s |+ (strlit "empty", ValWord empty)) s) with x in Body.
destruct(evaluate(create_choice,x)) as[r v] eqn:Choice;injection Body as <- <-.
assert(Cx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn [evaluate_body] in Choice;fold test in Choice.
assert(Read:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold test in Choice;cbn [eval] in Choice;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|] eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn [eval];rewrite E;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite T in Choice.
exact(Arm x v eq_refl Cx Choice).
Qed.

Theorem failed_descriptor_dispatch (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_descriptor_choice s u child empty o K Ch Empty Flag
(fun x z E C R=>Arms x z o E C R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[out|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(descriptor_release base parent prev q Gap Limit u t _ Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qz267d.

Module Qz267e.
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
Import Qzd65 Qzef6 Qzf0c Qz48b Qz3 Qz1 Qzf18 Qzde Qz18 Qz48c Qz1b41 Qz1c4d Qz10 Qze97 Qz5 Qz670 Qzc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma rollback_early_word {F}(s t:state 64 F) child bound account storage bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call C a L H.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

pose proof(child_access_rows_frame s en bound child account storage eq_refl Access)as Ra.
pose (O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(E:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)en)as(k & Debit).
destruct(owned_access_rollback en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links (owning_state_frame s en bs tx msg fence first O eq_refl C) BsR TxR MsgR Body Debit)
as(_ & Own & Keep & _).
refine(Keep _ _ a E _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz267e.

Module Qz267f.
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
Import Qz2541 Qz2545 Qz2544 Qz267c Qz2675 Qz267d Qz1736 Qz182c Qz2540 Qz200d Qz2344 Qz184b Qz2677 Qz267e Qz2548 Qz25a9 Qz21f7 Qz8b7 Qzef6 Qzf0c Qzd4 Qz131b Qz325 Qz4a Qz8b1 Qz127b Qz1305 Qzd52 Qz133e Qz18 Qz1311 Qz487 Qze67 Qz48c Qze93 Qz54 Qzf0d Qz5 Qz12c1 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_creation_early (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
@beacon_live HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(Qz325.finish_body,s)=(Some result,z) ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory z q=memory s q.
Proof.
intros M Gs Ls Fit Before After LowLog Ord Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & Cur & EnLink) Flow Run Fail q Lq Bound.
pose proof Cur as R.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(creation_cut s z child rec parent prev message result (proj1 M) Flow Cur A EnLink Run)
as(en & mid & Path & Frame & K & Ch & Ms & Pre & Next).
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Men.
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal (@globals _ _)Frame:globals en=globals s);exact Empty).
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LowLog Ord Fc Ae Ee Path K Ch Ms Pre)
as[Normal|(Gm & Protection & Records & Flag & Pres & Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
assert(LimitQ:w2n bs<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & oa & fa & wa & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(deposit_early head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LowLog Ord Fc Ae Ee Path K Ch Ms Pre LimitQ)
as[Normal|Early].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-L8;unfold gas_cell;rewrite <-Men;apply(proj1 Protection).
- rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia.
- apply(recovery_away child _ Fc);left;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc (or_introl eq_refl) B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_links s mid child child Safe Fc (or_introl eq_refl) msg Cells Links). }
pose proof(recovery_links s mid child parent Safe Fr (or_intror Above) msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }
rewrite <-(f_equal (@memory _ _) End:memory last=memory z).
refine(failed_descriptor_dispatch s parent prev q Gap ltac:(lia) u last child ew result
Um Ku Cu Eu Fu Fr Ev _ Flow Dispatch).
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
destruct(failed_arm_result_entry mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
rewrite(result_early bs pl rows n bo arr tx log builder msg fence first c y failed_message_result parent prev o
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Ok q Bound).
pose proof(mapped_preserved _ _ _ _ Roll Mx)as Ma.
assert(Ac:active_child a parent).
{ unfold active_child;rewrite <-(failed_accounting_key a c None _ (proj1 Ma) Account);exact(proj1(proj1 Ic)). }
rewrite(failed_accounting_frame a c parent None (proj1 Ma) Ac Account q).
2:{ intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct Jm as(_ & (ev & rec0 & aa & ak & Fch & _ & _ & (Ev0 & _) & _ & (limit & Rows) & Links) & _).
unfold active_child in Ev0;rewrite(proj1 St)in Ev0;injection Ev0 as <-.
injection View as Mem0 Dom Byte.
assert(Ru:child_access_rows x limit child aa ak).
{ destruct Rows as(A0 & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite MemX;exact(conj A0(conj B(conj Wa(conj Wb
(conj(truncate_row_data mid x limit aa MemX Dom Byte Ra)(conj(truncate_row_data mid x limit ak MemX Dom Byte Rb)Sep)))))). }
rewrite(rollback_early_word x a child limit aa ak bs pl rows n bo arr tx log builder msg fence first
Mx Name Fc Ru (child_message_links_frame mid x child msg MemX Links) Roll (proj1(proj1(proj2 Ix))) q Lq Bound).
rewrite MemX,Early by assumption;now rewrite Men.
Qed.
End Qz267f.
