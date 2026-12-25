From Candidate Require Import ProofBatch0065 ProofBatch0094 ProofBatch0083 ProofBatch0089 ProofBatch0044 ProofBatch0085 ProofBatch0076 ProofBatch0034 ProofBatch0075 ProofBatch0013 ProofBatch0001 ProofBatch0053 ProofBatch0000 ProofBatch0100 ProofBatch0038 ProofBatch0004 ProofBatch0124 ProofBatch0096 ProofBatch0123 ProofBatch0078 ProofBatch0091 ProofBatch0063 ProofBatch0010 ProofBatch0069 ProofBatch0056 ProofBatch0039 ProofBatch0051 ProofBatch0057 ProofBatch0055 ProofBatch0067 ProofBatch0066 ProofBatch0006 ProofBatch0035 ProofBatch0021 ProofBatch0062 ProofBatch0024 ProofBatch0002 ProofBatch0059 ProofBatch0040 ProofBatch0092 ProofBatch0054 ProofBatch0071 ProofBatch0082 ProofBatch0073 ProofBatch0088 ProofBatch0011 ProofBatch0095 ProofBatch0012 ProofBatch0037 ProofBatch0060 ProofBatch0036 ProofBatch0014 ProofBatch0058 ProofBatch0081 ProofBatch0003 ProofBatch0032 ProofBatch0007 ProofBatch0097 ProofBatch0023 ProofBatch0080 ProofBatch0122 ProofBatch0030 ProofBatch0121 ProofBatch0099 ProofBatch0072 ProofBatch0102 ProofBatch0064 ProofBatch0050 ProofBatch0045 ProofBatch0048 ProofBatch0101 ProofBatch0093 ProofBatch0119 ProofBatch0084 ProofBatch0087 ProofBatch0031 ProofBatch0103 ProofBatch0104 ProofBatch0043 ProofBatch0028 ProofBatch0029 ProofBatch0052 ProofBatch0027 ProofBatch0022 ProofBatch0041 ProofBatch0042 ProofBatch0025 ProofBatch0098 ProofBatch0120 ProofBatch0070 ProofBatch0109 ProofBatch0108 ProofBatch0111 ProofBatch0068 ProofBatch0077.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qz3100.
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
Import Qz133c Qz21bc Qz1c09 Qz1f38 Qz21ab Qz8b7 Qz1d10 Qz189f Qz44f Qz184e Qz1a9 Qz8b1 Qz23 Qzd52 Qz18 Qz1374 Qz248f Qz5d5 Qz81 Qz30ff Qz22f1 Qz3067 Qz3068 Qz30b6 Qz30bd Qz1981 Qz1377 Qz5 Qz1e.
Import BBCopy Qz127b.
Import Qz1f4a.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem account_storage_head input ctxt s0 k lower op s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->w2n sponge_frontier<=w2n bs ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->live_lookup_core s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->
lower<=clock t ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Kind Ready Buf Sponge (e & rr & aa & ak & _ & _ & _ & L) Core Journal After Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(Order & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Step:forall address lo items,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items /\
cache_placed t ws bs /\live_cache t ws item).
{ intros address lo items Prev.
destruct(account_dispatch_storage input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak ws item kb first (n2w 0) address lo items
D Kind Ready Buf Site U P Sponge Order Nest X Reserved0 Handles (proj2 L) Fetch Run Time GapKey After Work Prev (conj Place Cache))as(Post & Pl & Live & _).
exact(conj Post(conj Pl Live)). }
refine(storage_rows_motion s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q (proj1 Cache) Curr)as(-> & ->).
destruct Old as(_ & _ & _ & address & lo & prior & _ & Hist & Fl & _).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items & Prev & _).
destruct(Step address lo items Prev)as(_ & Pl & Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End Qz3100.

Module Qz3101.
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
Import Qz1f0a Qz21ab Qz218c Qz306c.
Import Qz1c09 Qz8b7 Qz156b Qz184e Qzd52 Qzed2 Qz22f1 Qz3067 Qz3068 Qz1981 Qz1377 Qz675 Qze97 Qz1828 Qz670 Qzc08 Qz159 Qzc06.
Import Qz1f4a Qzf0d.
Import Qz30b7.
Open Scope N_scope.

Theorem storage_after_cache_read {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
cache_record_gaps bs tx msg item ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner /\
exists post,placed_prefix t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg post /\
forall hp,heap_ptr_at s hp ->cache_separation_step hp item post) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t.
Proof.
intros builder Head LowLog After (_ & Live & _) Res Full Back Read.
destruct Head as((w & i & Gaps & _ & OldCache & _) & Loc & High & address & lo & prior & Low & R & Fl & Apart).
destruct(live_cache_unique s ws item w i Live OldCache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(Hp & _ & _ & _ & Tx & Fence & Msg & Bound & _).
assert(Inner:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros r I b len c k Part Seg.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- exact(Apart hp r Hp Rq (Reg r I) b len c k
(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Live Part))))) Seg).
- left;pose proof(Fl _ (Reg r I))as Min.
pose proof(proj1(inner_segment_span s hp r c k Rq Seg));lia. }
destruct(Read address lo inner Prev Gaps (Loc ws item Live) Inner)as((nextP & (rn & Data) & Floor) & post & (Placed & Cache) & NewGaps & Step).
pose proof(proj1 Cache)as Curr.
pose proof(Step hp Hp)as Grow.
split;[|exact(cache_motion_witness s t ws item post Live Curr Step)].
split;[exists ws,post;exact(conj NewGaps(conj Placed(conj Curr(cache_owns t ws post kb bs pl rows n bo arr tx log builder msg fence first Cache))))|].
split.
{ intros w q Now;destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
exact(Grow log journal_bytes LowLog ltac:(vm_compute;congruence) ltac:(lia) (Loc ws item Live)). }
split.
{ intros _ w q Now p r I b len Rel d size S Above.
destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
pose proof(Back p r I b len Rel)as Prev0.
pose proof Full as(owns & (h & os & fs & hot & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B) & Areas).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Areas p r I b len Prev0)as(Own & Hi).
destruct(B b len Own)as(Lb & Sz & EndB).
refine(Grow b len Lb ltac:(lia) EndB _ d size S).
intros c k Part.
destruct(Gaps c k Part)as(_ & _ & [Top|Below]).
- exact(High Res ws item Live p r I b len Prev0 c k Part Top).
- right;lia. }
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(_ & p0 & v & Hit & Rel)|(Above & w & it & Now & S)].
- exact(Apart hp r Hp Rq (Reg r I) b len c k (or_introl(conj Res(ex_intro _ p0(ex_intro _ v(conj Hit(Back p0 v Hit b len Rel)))))) Seg).
- destruct(live_cache_unique t ws post w it Curr Now)as(-> & ->).
destruct(inner_segment_span s hp r c k Rq Seg)as(Lc & WidthC & BoundC).
pose proof(Fl _ (Reg r I))as Min.
assert(Sep:forall d size,instance_segments item d size ->segment_apart c k d size).
{ intros d size Part;destruct(Inner r I d size c k Part Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia) ltac:(lia) BoundC Sep b len S);[right|left];assumption.
Qed.
End Qz3101.

Module Qz3102.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qze6b Qz1d0d Qzd7f Qze68 Qz3 Qz144e Qz1383 Qzde Qz473 Qz477 Qz18 Qze6a Qz2ac Qz11fd Qze93 Qz31e Qz81 Qz54 Qz5 Qz1010.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Lemma load_exit_frame {F}(Q:state 64 F->Prop)(h t x z:state 64 F) ev rec site args body ls rt r v:
(forall a b,state_frame b=state_frame a ->Q a ->Q b) ->
(forall stmt a b o,checked_effects(effect_function stack_effect 5)stmt=true ->
mapped a ->frame_record ev ->startup_stack a ev rec ->
evaluate(stmt,a)=(o,b) ->launch_flow o ->Q a ->Q b) ->
mapped h ->frame_record ev ->startup_stack z ev rec ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Q z ->Q t.
Proof.
intros Frame Stack M Fr St Run Good At Here En Body PostZ.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(mapped_preserved _ _ _ _ Body Mx)as Mz.
destruct(first_mark_run storage_binding (strlit "get_storage") (function_body guestFn_op_sload)
storage_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold storage_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(p & l & ty & w & u & _ & _ & _ & _ & Later)].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(storage_phrase,mid))as[out last]eqn:Exit.
destruct(caller_path_exit_frame _ _ _ _ _ Prefix out last Exit)as(end_ & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
cbn[calls_here]in Here;destruct Here as(_ & Ha);subst args.
destruct En as(vs & Args & Look & Left).
unfold storage_phrase in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_ && _)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in *;set(entry:=s)in * end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as <- <-.
refine(Frame y t Same (Stack tail entry y result ltac:(vm_compute;reflexivity) Mz Fr St Post _ (Frame z entry eq_refl PostZ))).
destruct result;[exact Good|contradiction].
- injection Exit as <- <-;destruct Good.
Qed.
End Qz3102.

Module Qz3103.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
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
Import Qz218c Qz1c32 Qz3 Qz184e Qzde Qzd52 Qz473 Qz18 Qze93 Qz31e Qz81 Qz3102 Qz5 Qz1010.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem load_exit_rows {F}(h t x z:state 64 F) ev rec site args body ls rt r v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address low inner:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner in
let Place:=fun st=>placed_prefix st ws next kb bs pl rows n bo arr tx log builder msg fence first in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->frame_record ev ->startup_stack z ev rec ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Rows z ->Place z ->Rows t /\Place t /\Qz30c9.account_snapshot z t bs tx.
Proof.
intros Rows Place B L M Fr St Run Good At Here En Body R P.
refine(load_exit_frame (fun st=>Rows st /\Place st /\Qz30c9.account_snapshot z st bs tx) h t x z ev rec site args body ls rt r v
_ _ M Fr St Run Good At Here En Body (conj R (conj P (account_snapshot_start z bs tx)))).
- intros a b Eq (A & C & Snap);split.
+ exact(rows_frame_step a b bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Eq A).
+ split;[|exact(account_snapshot_frame z a b bs tx Eq Snap)].
exact(placed_frame_eq a b ws next kb bs pl rows n bo arr tx log builder msg fence first Eq C).
- intros stmt a b o Check Map Frame Stack E Flow (A & C & Snap);split.
+ exact(rows_stack_step stmt a b ev rec 5 o bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner Check Map Frame Stack E Flow B L A).
+ split.
2:{ pose proof A as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
refine(account_snapshot_trans z a b bs tx Snap
(interval_accounts a b bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) D Byte _)).
intros p _ End _ _;exact(proj2(proj2(stack_phrase_catalog_footprint stmt a b ev rec 5 o Check Map Frame Stack E Flow)) p End). }
exact(placed_stack_phrase ws next kb bs pl rows n bo arr tx log builder msg fence first stmt a b ev rec 5 o Check Map Frame Stack E Flow C).
Qed.
End Qz3103.

Module Qz3104.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz1c13 Qz1f38 Qz20f7 Qz22ec Qz22ee Qz1c32 Qz1c46 Qz1f3a Qz1f17 Qz1d0a Qzef6 Qzf0c Qz3 Qz184e Qzde Qzd52 Qz18 Qzdf7 Qz54 Qz5 Qz670 Qz8f2 Qz6ac Qz159.
Import Qz182f Qz1659 Qz1d09.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma load_warm_rows {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb prior kbuf address lo items:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->cache_placed c ws bs ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Qz30c9.account_snapshot c t bs tx /\floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
cache_placed t ws bs /\(remaining_links c tx ->remaining_links t tx) /\
preserves_reservations c t bs tx msg fence first /\
(forall addr,readable_block c bs addr ->readable_block t bs addr) /\
forall h,heap_ptr_at c h ->exists top,heap_ptr_at t top /\w2n h<=w2n top.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run.
destruct(readable_storage_warm_trace c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run)
as((e & u & hp & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & E) & Records & _ & _ & Read & Post).
pose proof(key_buffer_rows c e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
(proj1 Order) Gap After G D B W Rows)as Re.
split.
{ pose proof Re as(_ & (_ & _ & _ & _ & _ & Te & _) & _).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tc & _) & _).
refine(account_snapshot_frame c u t bs tx E _).
refine(account_snapshot_trans c e u bs tx _ _).
- refine(interval_accounts c e bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Tc (fun _ _ R=>R) D B _).
intros p _ _ _ Safe;apply W;specialize(Safe (proj1 Order) Gap);lia.
- refine(nonblock_mutation_snapshot e u bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 160 52 56 4) _ rv Te (or_intror(or_introl eq_refl)) Slot Me T _).
left;exists (block_key_address bs),(n2w 1);auto. }
split.
{ exact(rows_frame_step u t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E
(warm_query_rows e u bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp (block_key_address bs) (n2w 1) rv
Me After Re (or_intror Slot) Tr H (or_intror Q) T K V Body)). }
pose proof Re as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
destruct(warm_query_owned e u bs tx msg fence first b hp _ _ rv
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto) Me Tables
(or_intror Slot) Tr H (or_intror Q) T K V Body)as(_ & Keep & _ & top & Ptr & Grow).
refine(conj Post(conj _(conj (proj2 Records)(conj _(conj Read _))))).
- refine(cache_placed_slab c t ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place _).
intros x L U;change(memory(state_frame t)x=memory c x);rewrite E;change(memory u x=memory c x).
rewrite(Keep (n2w 88)(w2n bs+80-88)x ltac:(left;left;do 5 right;auto)
ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia)).
apply W;left;destruct Order;lia.
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & Base & _) & _).
refine(preserve_reservations_trans c e t bs tx msg fence first
(buffer_reservations c e kb bs pl rows n bo arr tx log builder msg fence first Base K88 Fit Order G D B (fun ptr _ _ Safe=>W ptr Safe)) _).
refine(preserve_reservations_trans e u t bs tx msg fence first _ (preserve_reservations_frame u t bs tx msg fence first E)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction u bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(warm_query_owned e u bs tx msg fence first b hp _ _ rv Ow
ltac:(left;left;left;left;split;reflexivity) ltac:(left;left;right;split;reflexivity) ltac:(left;right;split;reflexivity) Me Joined
(or_intror Slot) Tr H (or_intror Q) T K V Body)).
- intros h Hp;unfold heap_ptr_at in H,Hp;rewrite G,Hp in H;injection H as <-.
exists top;split;[change(heap_ptr_at(state_frame t)top);now rewrite E|exact Grow].
Qed.
End Qz3104.

Module Qz3105.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0d Qz21de Qz1f13 Qz20f7 Qz218c Qz22ec Qz22ee Qz1c14 Qz1c15 Qz1c32 Qz1c46 Qz1c24 Qz1f3a Qz3 Qzf18 Qz1531 Qz184e Qzde Qz11ff Qzd52 Qz473 Qz1019 Qz1bef Qz1d08 Qzf21 Qz18 Qzdf7 Qz9d Qze89 Qz2ac Qz123e Qz31e Qz81 Qz3104 Qz5 Qz1010 Qz8f2 Qz6ac Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Definition load_prior {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr (base:word 64):=
floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
placed_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
remaining_links x tx /\readable_block x bs addr /\exists hp,heap_ptr_at x hp /\w2n base<=w2n hp.

Theorem load_prior_writer {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base:
let P:=fun u=>load_prior u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
qbb h ev rec x ->P x ->
f<>strlit "get_storage" ->P z /\Qz30c9.account_snapshot x z bs tx.
Proof.
intros P Floor Low Before Gap After M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank (Rows & (Place & Prefix) & Marks & Read & top & Ptr0 & Le) Get.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->P z /\Qz30c9.account_snapshot x z bs tx).
{ intros G W.
destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws cache kb
K88 KB Order Prefix G D B (or_intror W))as(Keep & _ & _ & Key & Post).
split.
2:{ refine(interval_accounts x z bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ R=>R) D B _).
intros p Min _ _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe Lo Gap);lia. }
refine(conj _(conj (conj _ Post)(conj(proj2 Keep Marks)(conj(Key addr Read)_)))).
- destruct W as[Early|Block].
+ exact(evm_buffer_rows x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb
K88 ltac:(lia) Before After G D B Early Rows).
+ exact(key_buffer_rows x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Lo Gap After G D B Block Rows).
- apply(cache_placed_slab x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];lia.
- exists top;split;[unfold heap_ptr_at;now rewrite G|exact Le]. }
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
destruct(load_warm_rows c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb prior kbuf address lo items
Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L Order
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low (proj1(placed_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl (conj Place Prefix)))
K88 KB Before Gap After
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows) Body)
as(Snap & Rz & Post & Pl & LinksZ & _ & Key & Grow).
split.
2:{ exact(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx)) Snap). }
destruct(Grow top Ptr0)as(stop & PtrZ & Ge).
refine(conj Rz(conj (conj Pl Post)(conj (LinksZ(proj2(call_records_frame x c tx msg eq_refl) Marks))(conj (Key addr (readable_block_frame x c bs addr eq_refl Read))_)))).
exists stop;exact(conj PtrZ (N.le_trans _ _ _ Le Ge)).
+ contradiction Get;reflexivity.
Qed.
End Qz3105.

Module Qz3106.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0c Qz21de Qz20f7 Qz1c32 Qzd4 Qz184e Qz4a Qzd52 Qz3105 Qz11ab Qz1701 Qz5 Qz670 Qzdde Qz159 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma load_prior_heap {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base:
let P:=fun u=>load_prior u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
memaddrs z=memaddrs x ->be z=be x ->
(forall a,w2n a+8<=scratchStart ->memory z a=memory x a) ->P x ->P z.
Proof.
intros P Before After Keys Ws Counters Dom Byte LowW (Rx & (Place & Cx) & Marks & Read & start & Init & Le).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Hp & A & Lim & BT & TF & FM & MF & FH & _).
assert(Ptr:forall hp,heap_ptr_at x hp ->heap_ptr_at z hp)by(intros p H;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(Rz:floored_rows z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items).
{ refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ Counters Before After).
constructor;[exact Hp|exact(Ptr _ Hp)|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros q End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
change(w2n top<=scratchStart)in Lim.
refine(conj Rz(conj (conj _ (cache_prefix_data ws cache kb bs pl rows n bo arr tx log builder msg fence first x z Keys Ws Dom Byte LowW Cx))
(conj _ (conj _ (ex_intro _ start(conj(Ptr start Init)Le)))))).
- apply(cache_placed_slab x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Cx Place).
intros;apply LowW;lia.
- refine(proj2(call_records_heap x z bs pl rows n bo arr tx log builder msg fence first top RM RMz Hp Dom Byte _) Marks).
intros;apply LowW;lia.
- destruct Read as(hp & q & H & Slot & Row & Size & Pos).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists top,q;refine(conj(Ptr top Hp)(conj _(conj _(conj Size Pos)))).
+ split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite LowW;[exact(proj2 Slot)|]].
rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia.
+ apply(truncate_row_segments x z top q Row Dom Byte).
intros b len a Seg Point;apply LowW;pose proof(row_segments_below x top q b len Row Seg).
unfold contained_word in Point;lia.
Qed.
End Qz3106.

Module Qz3107.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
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
Import Qze71 Qz218c Qz1c28 Qz3 Qz2b5 Qz184e Qzde Qz1c2d Qzd52 Qz473 Qz1bef Qz1c2b Qz1d08 Qzf21 Qz18 Qzdf7 Qze89 Qz2ac Qz123e Qz31e Qz81 Qz22f1 Qz3103 Qz3105 Qz3106 Qz306c Qz1701 Qz5 Qz1010 Qz1577 Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_post {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:=
floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
exists next,placed_prefix x ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\cache_separation_step base cache next.

Theorem load_body_rows {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base:
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>load_post x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->P h ->
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->P x ->Post z /\Qz30c9.account_snapshot x z bs tx) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->Post t /\Qz30c9.account_snapshot h t bs tx.
Proof.
intros P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
set(Snap:=fun x=>Qz30c9.account_snapshot h x bs tx).
assert(Advance:forall x y:state 64 F,P x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y (Rows & _) Prior Dom Byte W.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros q _ End _ _;exact(W q End). }
set(I:=fun x=>P x /\Snap x \/Post t /\Snap t).
assert(End:I t).
2:{ destruct End as[((R & Pl & _) & Finish)|Result];[|exact Result].
split;[|exact Finish].
split;[exact R|exists cache;split;[exact Pl|split;[exact Loc|]]].
intros ptr len _ _ _ Sep;exact Sep. }
refine(proj2(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (or_introl (conj Init(account_snapshot_start h bs tx))) Q Run Good)).
- intros x z E D B [(Prior & Path)|Result];[left|now right].
split.
2:{ refine(Advance x z Prior Path D B _);intros;now rewrite(f_equal fst E:memory z=memory x). }
refine(load_prior_heap x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try (intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At (Bank & Prior) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[(Prior & Path)|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[|exact(Advance x z Prior Path Dom Byte LowW)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(load_prior_heap x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+ intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z r (proj1 Mx) Body).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z r (proj1 Mx) Body).
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank [(Prior & Path)|Result] Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
destruct(Get x z site args body ls rt v At Here En Body Bank Prior)as((Rz & next & Pl & LocZ & Step) & ReadSnap).
destruct(load_exit_rows h t x z ev rec site args body ls rt o v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address lo items
Before After M Fr (proj1(proj1(proj1 Bz))) Run Good At Here En Body Rz Pl)as(Rt & Pt & ExitSnap).
split;[|exact(account_snapshot_trans h x t bs tx Path(account_snapshot_trans x z t bs tx ReadSnap ExitSnap))].
split;[exact Rt|exists next;exact(conj Pt(conj LocZ Step))]. }
left;destruct(load_prior_writer h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data & Step).
exact(conj Data(account_snapshot_trans h x z bs tx Path Step)).
Qed.
End Qz3107.

Module Qz3108.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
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
Import Qz1ef9 Qz1f0c Qz1c13 Qz20f7 Qz218c Qz1f0e Qz3 Qz17c Qz184e Qz1a9 Qzde Qzd52 Qz473 Qz18 Qz2c Qze93 Qz81 Qz54 Qz22f1 Qz3107 Qz306c Qz5 Qzdde.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem load_dispatch_return (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:
let Post:=fun x=>load_post x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sload)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sload,h)=(r,y) ->finish_or_error r ->
(Post y /\Qz30c9.account_snapshot h y bs tx) /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->Post t /\Qz30c9.account_snapshot s t bs tx.
Proof.
intros Post Fetch Ms Fr Gap Low Before After Prefix Handler Run.
set(End:=exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\cache_separation_step base cache next).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->End /\Qz30c9.account_snapshot s t bs tx).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H.
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & _);destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(En & Snap);exact(conj(conj Rt En) Snap). }
refine(placed_rows_dispatch Q KeepQ frame_dispatch_call s s t ev rec 84 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) (reached_root _ _) Fetch Ms Fr Gap Low Before After _ Run).
intros h y r Body Eq Eval Good.
destruct(Handler h y r Body Eq Eval Good)as(((Ry & next & (Py & Cy) & Gaps & Step) & Snap) & Sy).
split;[exact Ry|split;[|exact Sy]].
intros Dm Byte Keys Words.
split.
2:{ pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans s h t bs tx (account_snapshot_frame s s h bs tx Eq(account_snapshot_start s bs tx)) _).
refine(account_snapshot_trans h y t bs tx Snap
(interval_accounts y t bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) Dm Byte _)).
intros p _ Last _ _;exact(Words p Last). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
exists next;split;[split|exact(conj Gaps Step)].
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
- exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End Qz3108.

Module Qz3109.
Import Qz6a5 Qz30d4 Qz30c9 Qz30cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qzd65 Qzdef Qz1f1a Qz1f0d Qz1c13 Qz1f38 Qz227c Qz20f7 Qz22ec Qz1c46 Qz1c11 Qz1f3a Qz1c0f Qz3 Qz1385 Qz1 Qz150 Qz16a Qz1388 Qz1531 Qz184e Qz11ff Qzd52 Qz18 Qzdf7 Qz9d Qz54 Qz24a8 Qz24a9 Qz5 Qz670 Qz1010 Qz8f2 Qz6ac Qz1530 Qz134c Qz159 Qz8f.
Import Qz182f Qz1659 Qz1d09.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem storage_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb prior kbuf address floor items:
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items ->88<=w2n ws ->cache_placed c ws bs ->
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\
cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
cache_placed mid ws bs /\
floored_rows mid bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items /\
Qz30c9.account_snapshot c mid bs tx /\preserves_reservations c mid bs tx msg fence first /\
forall hp,heap_ptr_at c hp ->exists top,heap_ptr_at mid top /\w2n hp<=w2n top.
Proof.
intros Low Room Gap After Rows WS Place M Addr Sk Order Links Cache Key Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Rc0 & _) & _).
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
* exact(linked_storage_rows x1 mid bs pl rows n bo arr tx log builder msg fence first prior kbuf address floor items
Mx After Order (proj1 Lx)
(key_buffer_rows c x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items
(proj1 Order) Gap After G1 D1 B1 Buf Rows) (bind_same _ _ _) Mark).
* split.
1:{ refine(account_snapshot_trans c x1 mid bs tx _
(transaction_read_snapshot x1 mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 24 52 56 32) "k" (block_key_address bs)
Rx ltac:(cbn;auto 8) Mx (bind_same _ _ _) Mark)).
refine(interval_accounts c x1 bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Rc0 (fun _ _ W=>W) D1 B1 _).
intros p _ _ _ Safe;apply Buf;specialize(Safe (proj1 Order) Gap);lia. }
split.
2:{ intros hp Hp.
destruct(proj1 Cache)as(h & H & A & Lim & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Hx:heap_ptr_at x1 hp)by(unfold heap_ptr_at;change(globals x1)with(globals z1);rewrite G1;exact Hp).
destruct(checked_success_heap_growth (mark_read_call 24 "k") x1 mid hp None ltac:(vm_compute;reflexivity) Mx Hx A Lim Mark Logic.I)as(top & Ptr & _ & Grow & _).
exists top;exact(conj Ptr Grow). }
refine(preserve_reservations_trans c x1 mid bs tx msg fence first
(buffer_reservations c x1 kb bs pl rows n bo arr tx log builder msg fence first Rc0 Low Room Order G1 D1 B1
(fun a _ _ W=>U1 a W)) _).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations x1 bs tx msg fence first base X Rx RX)as Joined.
apply(runtime_table_restriction mid bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(linked_storage_mark x1 mid bs tx msg fence first Ow
ltac:(left;left;left;left;split;reflexivity) ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity) Mx Joined
(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) (proj1 Lx) Order (bind_same _ _ _) Mark)).
Qed.
End Qz3109.

Module Qz310a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc0d Qzc08 Qzc09 Qz673 Qz670 Qz662 Qz17c Qz1074 Qz159 Qz4f Qz1 Qz4a Qz184 Qzd4 Qz18 Qz5 Qz3.
Import Qz515 Qz66f Qzc06 Qz672 Qzc07 Qz5b7 Qz5ad Qz671 Qz10e4 Qzed2.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The packet frame used for memory equality needs 24 bytes. Geometric
   separation alone needs only the end of each interval below the heap. *)
Theorem insert_preserves_ranges {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
table_contents s hp tab size stride a ->segments_avoid owns tab stride a ->
(forall b n,owns b n ->w2n b+n<=w2n hp) ->
(forall cell,query_words key size cell ->exists b n,owns b n /\contained_word b n cell) ->
w2n key+size<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n tab ->
table_key_width size ->stride=8*lanes ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_contents t stop tab size stride new /\segments_avoid owns tab stride new.
Proof.
intros(Min & Ak & An & Ao & End & Shape) Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay & Head & Empty)|(p & q & Ready & Range & Twice)].
- pose proof(empty_table_set_ready s t tab (n2w 1) size stride (array_keys a) (array_nodes a) (array_order a) (n2w 0) (array_capacity a) (Word value) ret M T V
Empty Head ltac:(change(1<=2*array_half a);lia) ltac:(change(0<2*array_half a);lia) Lay Run)as(G & Ready).
exists hp,a;split;[unfold heap_ptr_at;rewrite G;exact H|].
split;[exact A|split;[lia|split;[|exact Sep]]].
refine(conj Min(conj Ak(conj An(conj Ao(conj End _))))).
right;exists(n2w 1),(n2w 2);split.
+ apply singleton_ready_routed;[unfold array_capacity;lia|exact Ready].
+ change(0<2<=2*array_half a /\2=2*1);lia.
- assert(L:owned_heap_table s hp tab size stride(separated_segments owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
assert(Post:exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments owns tab stride)).
{ eapply insert_owned_heap_table;[exact L| |exact H|exact A|exact High|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+ intros ks ns os cap ns' os' Gap Nodes Order b len Hb.
destruct(Gap b len Hb) as(Header & _);pose proof(Bounds b len Hb)as Bound.
split;[exact Header|split;[left;exact Bound|split;left;lia]].
+ intros ks ns os cap pos next Fresh Gap.
pose proof Fresh as (((_ & _ & _ & _ & Small & _) & _) & _).
apply resident_from_separation;[unfold table_key_width in Width;lia|exact Small|exact Fit| |].
* intros cell Kind;destruct(Query cell Kind) as(b & len & Hb & [_ Last]);specialize(Bounds b len Hb);lia.
* intros cell Kind;destruct(Query cell Kind) as(b & len & Hb & Own).
destruct(Gap b len Hb) as(A1 & B & C & D);unfold table_regions.
pose proof (contained_outside _ _ _ _ _ Own A1);pose proof (contained_outside _ _ _ _ _ Own B);
pose proof (contained_outside _ _ _ _ _ Own C);pose proof (contained_outside _ _ _ _ _ Own D);tauto.
}
destruct Post as(stop & P & Al & Span & R).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Contents & S).
exists stop,new;exact(conj P(conj Al(conj Span(conj Contents S)))).
Qed.
End Qz310a.

Module Qz310b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc0d Qzc08 Qzc09 Qz673 Qz670 Qz662 Qz17c Qz1074 Qz159 Qz4f Qz1 Qz4a Qz184 Qzd4 Qz18 Qz5 Qz3.
Import Qz11c5 Qz310a Qzed2 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition cache_range_step (hp:word 64) item next:=
forall b len,w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
forall c k,instance_segments next c k ->segment_apart b len c k.

Lemma cache_range_identity hp item:cache_range_step hp item item.
Proof. intros b len _ D;exact D. Qed.

Lemma cache_range_earlier (hp h:word 64) item next:
w2n hp<=w2n h ->cache_range_step h item next ->cache_range_step hp item next.
Proof. intros G Step b len L;exact(Step b len ltac:(lia)). Qed.

(* Only the key and ws need a packet-sized read frame. Retain the
   geometry of every disjoint old range by replaying the setter with
   this extra range and identifying its output by table address. *)
Theorem cache_setter_ranges {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->apart_from owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32 (witness_cache_regions ws owns) key ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws(replace_arrays item arrays) /\apart_from owns(replace_arrays item arrays) /\
cache_range_step hp item (replace_arrays item arrays) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low Cache Away Bounds Query T K V Run.
destruct(witness_cache_setter_retains_regions s t hp ws item owns key value ret M H A Limit Low Cache Away Bounds Query T K V Run)
as(stop & arrays & Ptr & Al & Span & Next & Clear & Keep).
exists stop,arrays;refine(conj Ptr(conj Al(conj Span(conj Next(conj Clear(conj _ Keep)))))).
destruct Cache as(_ & _ & Width & Older & Ready).
destruct Query as(Fit & Cover).
set(regions:=witness_cache_regions ws owns).
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
assert(Apart:apart_from regions item).
{ intros b len c n [(-> & ->)|Own] Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(instance_span s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
intros b n Before Gap.
set(X:=fun (c:word 64) k=>regions c k \/ (c=b /\k=n)).
assert(Sep:apart_from X item).
{ intros c k d j [R|(-> & ->)];[exact(Apart c k d j R)|exact(Gap d j)]. }
destruct Ready as(Base & Key & Wide & Contents).
destruct(insert_preserves_ranges s t hp (table_address item)(table_bytes item)(table_stride item)(table_lanes item)
(table_arrays_at item) X key value ret Contents (proj1(apart_as_segments X item)Sep)
ltac:(intros c k [R|(-> & ->)];[exact(proj2(proj2(RegionBounds c k R)))|exact Before])
ltac:(intros a W;rewrite Width in W;destruct(Cover a W)as(c & k & R & Cell);exists c,k;exact(conj(or_introl R)Cell))
ltac:(now rewrite Width) H A Limit Base Key eq_refl M T K V Run)
as(top & other & _ & _ & _ & New & S).
assert(R:instance_ready t top (replace_arrays item other))by exact(conj Base(conj Key(conj Wide New))).
destruct Next as(_ & _ & _ & _ & Actual).
pose proof(reusable_address_unique t stop top (replace_arrays item arrays)(replace_arrays item other)
(fresh_instance_is_reusable _ _ _ Actual)(fresh_instance_is_reusable _ _ _ R)eq_refl)as E.
rewrite E;intros c k;exact(proj2(apart_as_segments X (replace_arrays item other)) S b n c k (or_intror(conj eq_refl eq_refl))).
Qed.
End Qz310b.

Module Qz310c.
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
Import ZArith.

Import Classical.

Import alignment.
Import Qz4f5 Qz1c6 Qz123d Qzd4 Qz3 Qz1 Qz1218 Qzfbb Qz1388 Qz1b3d Qz18 Qz673 Qz1000 Qz887 Qz1c06 Qz31e Qz81 Qz55 Qz150f Qz5 Qz670 Qzc08 Qz1010 Qz159 Qzc06 Qz63 Qz11c1 Qz11c5 Qz4f Qzc0d.
Import Qz20e9 Qz310b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition trie_ranges {F}(t:state 64 F)(hp ws:word 64)item:=
exists stop next,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws next /\cache_range_step hp item next.

Lemma trie_ranges_transfer {F}(x y:state 64 F) hp ws item:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
trie_ranges x hp ws item ->trie_ranges y hp ws item.
Proof.
intros E D B(stop & it & P & S & C & Step).
pose proof(f_equal snd E)as Gg;cbn in Gg.
exists stop,it;split;[unfold heap_ptr_at in *;rewrite Gg;exact P|].
exact(conj S(conj(cache_transfer x y stop ws it E D B C)Step)).
Qed.

Theorem ws_trie_ranges {F}(e t:state 64 F) root hp fp sp ws item owns v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32(witness_cache_regions ws owns)root ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
trie_ranges t hp ws item.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[function_body]in Run.
destruct(dec_peel _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(table_address item))e)in *.
destruct(returning_local_binding _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(Qz1388.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:memory_globals n1=memory_globals e)by(unfold n1,memory_globals;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=guest_table)by exact Cm1.
assert(Base:trie_ranges e hp ws item).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|apply cache_range_identity]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1 & _ & Bu1 & _).
subst t u;apply(trie_ranges_transfer e);[unfold memory_globals in *;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(returning_local_binding _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(checked_scalar_call_argument n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:arena_pointers e2 hp fp sp)by(unfold arena_pointers in *;rewrite Ge2;exact P).
assert(Cache2:witness_storage_cache e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(decoder_retains_witness_cache e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
destruct(public_decoder_heap_aligned e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' & Pstop' & Al & _).
assert(Es:stop'=stop)by(unfold heap_ptr_at in *;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(mapped_preserved _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=guest_table)by exact(proj1 Mm2).
pose proof(fun Hf=>returning_sequence _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(table_address item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as <-;injection Eok as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:witness_storage_cache e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:heap_ptr_at e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop)
by(intros b len Ob;destruct(Bound b len Ob)as(X1 & X2 & X3);repeat split;lia).
destruct(cache_setter_ranges e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3 & arrays & P3' & Al3 & Span3 & CacheZ & _ & Step & _).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1 & _ & Br1 & _).
subst t u last u3.
apply(trie_ranges_transfer z3);[unfold memory_globals in *;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(replace_arrays item arrays);split;[exact P3'|split;[lia|exact(conj CacheZ(cache_range_earlier hp stop item _ (proj1 Span) Step))]].
Qed.
End Qz310c.

Module Qz310d.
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
Import Qz1eea Qz20eb Qz20ef Qz20da Qz20ee Qz20ea Qz20ed Qz17c Qz1eed Qz450 Qz1a9 Qz23 Qz5d5 Qz5f7 Qz1067 Qz11c8 Qz54 Qz150f Qzc54 Qze3 Qz1e Qz11d0.
Import Qz2301.
Import Qzc09 Qz1 Qz44f Qz41a Qz18 Qz2ac Qz20e8 Qzc3d Qz81 Qz5 Qzc08 Qz1073 Qz20e6 Qz1d13 Qz159 Qz63 Qz4f Qzc0d Qz20e9.
Import Qz662 Qz673 Qz11c5 Qz670.
Import Qz2496 Qz310c Qz310b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem published_trie_ranges {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item v:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->w2n sponge_frontier<=w2n ws ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->
88<=w2n empty ->w2n empty+32<=w2n ws ->
reached cache_reader_body s cache_body e ->
guest_arenas e ->(exists h,heap_ptr_at e h /\w2n hp<=w2n h /\witness_storage_cache e h ws item) ->
evaluate(cache_body,e)=(Some(panSem.Return v),t) ->
trie_ranges t hp ws item.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into
(h & f & p & Ar & Ord) (h' & P & Span & C) Run.
unfold heap_ptr_at in P;rewrite(proj1 Ar)in P;injection P as <-.
pose proof(published_account_leaf_interval s hp ws nib lo hi M (proj1 A)
(proj1(proj2 O)) Layout Forest Floor Nib Room)as Leaf.
destruct(trie_root_window s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(root & R & L & U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
set(X:=fun (b:word 64) len=>b=n2w 88 /\len=w2n ws+40-88).
pose proof C as(_ & _ & _ & Before & Ready).
assert(Apart:apart_from X item).
{ intros b len c k (-> & ->) Sg;left;pose proof(proj1(instance_span e h item c k Ready Sg)).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len (-> & ->).
pose proof(proj2(instance_span e h item _ _ Ready (or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Query:owned_query 32 (witness_cache_regions ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a (j & J & ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;split;reflexivity|].
unfold contained_word;rewrite(query_cell_address root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod (w2n root+j)8 ltac:(discriminate));lia. }
destruct(ws_trie_ranges e t root h f p ws item X v (path_mapped _ _ _ _ M Into) R C Ar Ord
(proj1(proj2 Ord)) Low Apart Valid Query Run)as(top & next & Ptr & Grow & Cache & Step).
exists top,next;split;[exact Ptr|split;[lia|exact(conj Cache(cache_range_earlier hp h item next Span Step))]].
Qed.

Theorem dispatch_trie_ranges input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:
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
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\cache_range_step hp item next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(dispatch_root_cache input ctxt s0 k sys x z lower hp hp ws item v D Sys
(reached_trans _ _ _ _ _ _ At Read) U P H (conj(N.le_refl _)(proj1(proj2 O))) Work (witness_cache_frame_eq s x hp ws item Frame WC) Get
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(heap_ptr_at(state_frame t)h);rewrite Done;exact Hz|exact(conj(witness_cache_frame_eq z t h ws item Done Cz)(cache_range_identity hp item))].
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
destruct(published_trie_ranges s e y hp fp sp lo hi ws nib empty code_hash item out Ms A O Layout Forest (proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae (ex_intro _ h(conj He(conj(proj1 Bz)(witness_cache_frame_eq z e h ws item Entry Cz))))
Call)as(top & next & Hy & Grow & Cy & Away).
assert(Hu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Next;exact Hy).
destruct(dispatch_trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|exact(conj(witness_cache_frame_eq last t fin ws next Exit Cf)Away)].
Qed.

Theorem dispatch_after_mark_ranges input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\cache_range_step hp item next.
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Run Time.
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
destruct(dispatch_trie_ranges input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|split;[exact(witness_cache_frame_eq z t top ws next Frame Ready)|exact Away]].
Qed.
End Qz310d.

Module Qz310e.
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
Import Qz1c12 Qz1c09 Qz1f38 Qz21ab Qz218c Qz20ef Qz1a9 Qz1321 Qzdf7 Qz5d5 Qz1067 Qz81 Qz11c8 Qz22f1 Qz2497 Qz306c Qz2496 Qz5 Qz670 Qzc08 Qz1e Qz159.
Import Qz310d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_resume_separated input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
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
cache_placed s ws bs ->
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\cache_separation_step hp item next.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place.
destruct(dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_ & next & Gap & Keep & Cache).
exists next;split;[exact(conj(Keep Place)Cache)|split;[exact Gap|]].
destruct Live as(h & H & _ & _ & Min & Ready).
pose proof(proj1 Lay)as Ptr;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(dispatch_after_mark_ranges input ctxt s0 fuel sys s t lower hp ws item ret
D Sys At U P Work Ptr Ready Reader Run Time)as(top & other & Pt & New & Apart).
pose proof Cache as((hp' & Ptr' & Al & Max & _) & _).
unfold heap_ptr_at in Pt,Ptr';rewrite Pt in Ptr';injection Ptr' as <-.
assert(Curr:live_cache t ws other)by(exists top;exact(conj Pt(conj Al(conj Max(conj Min New))))).
destruct(live_cache_unique t ws next ws other (proj1 Cache) Curr)as(_ & ->).
intros b len _ _ Bound;exact(Apart b len Bound).
Qed.
End Qz310e.

Module Qz310f.
Import Qz30ca Qz30c9 Qz4a Qzd4.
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
Import Qz249c Qz20b4 Qz218c Qz1ef7 Qz1ef5 Qz20ef Qz2f2 Qz17c Qz1eed Qz450 Qz1850 Qz44f Qz184e Qz1a9 Qz23 Qzd52 Qz455 Qz1ba Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qz11c8 Qz249e Qz22f1 Qz310e Qz306c Qz2496 Qzc54 Qze3 Qze99 Qz5 Qz670 Qzc08 Qz1e Qz159.
Import Qz182f Qz1321.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_resume_rows input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first ret prior kbuf address lo inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
storage_key_order bs tx ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->reader_ready s ws ->
floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Qz30c9.account_snapshot s t bs tx /\preserves_reservations s t bs tx msg fence first /\floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner) /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall hp,heap_ptr_at s hp ->cache_separation_step hp item next.
Proof.
intros D start Sys At U P Work WS Order K88 KB Before After
(Place & Live & Key & Kb & hp & old & fresh & warm & Lay & Sep) Loc Reader Rows Journal ClearInner Run Time.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _).
split.
2:{ destruct(dispatch_resume_separated input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work ltac:(lia) Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place)as(next & Post & Gaps & Step).
exists next;split;[exact Post|split;[exact Gaps|]].
intros h0 P0;unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-;exact Step. }
destruct Live as(h & Ptr & _ & _ & Min & WC).
set(tables:=inner++(old++fresh)++warm)in *.
set(X:=setter_read_segments bs tx msg log tables)in *.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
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
assert(Clear:apart_from X item).
{ intros b len c k [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Part)]]]|(-> & ->)] Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- unfold tables in I;apply in_app_or in I as[I|I].
+ destruct(ClearInner r I c k b len Seg Part);[right|left];assumption.
+ destruct(Sep r I c k b len (or_intror Seg) Part);[right|left];assumption.
- exact(Journal c k Seg). }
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
assert(KeepLayout:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a A;apply Cells;left.
destruct A as[Part|[Part|[Part|(r & b & len & I & Sg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
{ pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _).
refine(sparse_account_snapshot s t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply KeepLayout;left.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros row Member.
assert(InGroup:List.In row ((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Group row (in_or_app _ _ _(or_intror InGroup))))|].
intros b len a Part Cell;apply KeepLayout;right;right;right;exists row,b,len;auto. }
split;[exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte KeepLayout)|].
exact(emitter_rows_post s t stop bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp old fresh warm inner
Rows Lay After Dom Byte Counters Bs Ts Cells Top Al Span).
Qed.
End Qz310f.

Module Qz3110.
Import Qz30d6 Qz30c9 Qzf19.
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
Import Qz1f0d Qz1c13 Qz1f38 Qz20f7 Qz20d7 Qz218c Qz22ec Qz2494 Qz2304 Qz1c32 Qz1c11 Qz1f24 Qz3 Qz1 Qz184e Qz1a9 Qz23 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qze1 Qz81 Qz8b8 Qz11c8 Qz54 Qz22f1 Qz2491 Qz2492 Qz310f Qz306c Qzc54 Qze97 Qz5 Qz670 Qzc08 Qz1e Qz159.
Import Qz182f Qz1659 Qzd65.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_rows body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+32<=w2n bs ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,instance_segments item u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
Qz30c9.account_snapshot c t bs tx /\
preserves_reservations c t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall hp,heap_ptr_at c hp ->cache_separation_step hp item next.
Proof.
intros D start Choice Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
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
- split;[exact(account_snapshot_frame c c t bs tx E(account_snapshot_start c bs tx))|].
split;[exact(preserve_reservations_frame c t bs tx msg fence first E)|].
split;[exact(rows_frame_step c t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L E Rows)|].
exists item;split;[exact(placed_frame_eq c t ws item kb bs pl rows n bo arr tx log builder msg fence first E (conj Placed Cache))|].
split;[exact Loc|intros hp H q len _ _ _ Clear;exact Clear].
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
assert(RowsB:floored_rows before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner).
{
apply(rows_frame_step marked before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Next).
exact(proj2(readable_storage_block_rows mark marked bs pl rows n bo arr tx log builder msg fence first prior kbuf address low inner addr val
Mm L Rk (rows_frame_step c mark bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Entry Rows) A Write)).
}
assert(Place:cache_placed before ws bs).
{
apply(cache_placed_slab c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory c).
}
destruct(dispatch_resume_rows input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first v prior kbuf address low inner
D Sys Path U P Work WS Order K88 KB B L (conj Place Cb) Loc Ready RowsB Log Sep Read Time)
as((AfterMark & Resume & Rt) & next & Pc & Gaps & Grow).
split.
{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
refine(account_snapshot_frame c done_ t bs tx Exit _).
refine(account_snapshot_trans c before done_ bs tx _ AfterMark).
refine(account_snapshot_frame c marked before bs tx Next _).
refine(account_snapshot_trans c mark marked bs tx
(account_snapshot_frame c c mark bs tx Entry(account_snapshot_start c bs tx)) _).
refine(mark_block_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first addr val
(runtime_msg_state_frame c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry RM0) _ Mm A Write).
destruct Rk as(h0 & row & Hp0 & Slot0 & R0 & Size0 & [(Hi & Fit0)|Resident]).
- left;left;split;[exists h0,row;auto|rewrite Size0 in Fit0;auto].
- right;exists h0,row;auto 6. }
split.
{ refine(preserve_reservations_trans c mark t bs tx msg fence first
(preserve_reservations_frame c mark bs tx msg fence first Entry) _).
refine(preserve_reservations_trans mark marked t bs tx msg fence first _
(preserve_reservations_trans marked before t bs tx msg fence first
(preserve_reservations_frame marked before bs tx msg fence first Next)
(preserve_reservations_trans before done_ t bs tx msg fence first Resume
(preserve_reservations_frame done_ t bs tx msg fence first Exit)))).
destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _).
assert(Tables:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)
by(exists h0,o0,f0,w0;exact Lay0).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations mark bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction marked bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(readable_storage_mark_owned mark marked bs tx msg fence first addr val Ow Mm Rk A Write Joined
ltac:(left;left;left;left;split;reflexivity) ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity))). }
split;[exact(rows_frame_step done_ t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Rt)|].
exists next;split;[exact(placed_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H.
destruct(proj1 Cache)as(h0 & Hp & _ & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Init:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite Entry;exact H).
destruct(returning_marked_heap_floor (function_body guestFn_record_pre_state_read) mark marked(w2n hp)val (proj1 Mm) eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Init(conj(N.le_refl _)Limit)))Write)as(top & Ptr & BoundTop).
assert(Top:heap_ptr_at before top)by(change(heap_ptr_at(state_frame before)top);rewrite Next;exact Ptr).
intros u len Lo Sz Fit;exact(Grow top Top u len Lo Sz ltac:(lia)).
Qed.
End Qz3110.

Module Qz3111.
Import Qz30d6 Qz30c9 Qzf19.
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
Import Qz1c13 Qz1f38 Qz218c Qz22ec Qz1c32 Qz1c11 Qz1f3a Qz1 Qz184e Qz1a9 Qz23 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz22f1 Qz306c Qz3109 Qz3110 Qze3 Qz5 Qz670 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac Qz159.
Import Qz182f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem storage_get_rows input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=read_storage_body in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->remaining_links c tx ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,instance_segments item u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
Qz30c9.account_snapshot c t bs tx /\
preserves_reservations c t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall hp,heap_ptr_at c hp ->cache_separation_step hp item next.
Proof.
intros D start body Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Mc.
assert(W88:88<=w2n ws)by(pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge;lia).
destruct(storage_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb prior kbuf address low inner
K88 KB Gap L Rows W88 Placed Mc Addr Sk Order Links Cache Key Run)
as(mid & last & Lex & End & Exit & Arg & Readable & Prefix & Place & R & FromKey & Early & Grow).
destruct(storage_read_rows read_storage_suffix input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner
D (or_intror eq_refl) Sys (reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Lex)) U P Work WS B L Prefix Place Loc Order Readable Arg K88 ltac:(lia)
R Log Sep End Cut)as(FromRead & Late & Last & post & Pc & Gaps & Step).
split;[exact(account_snapshot_frame c last t bs tx Exit(account_snapshot_trans c mid last bs tx FromKey FromRead))|].
split;[exact(preserve_reservations_trans c mid t bs tx msg fence first Early
(preserve_reservations_trans mid last t bs tx msg fence first Late
(preserve_reservations_frame last t bs tx msg fence first Exit)))|].
split;[exact(rows_frame_step last t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Last)|].
exists post;split;[exact(placed_frame_eq last t ws post kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H b len Low Sz Bound;destruct(Grow hp H)as(top & Ptr & Le).
exact(Step top Ptr b len Low Sz ltac:(lia)).
Qed.
End Qz3111.

Module Qz3112.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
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
Import Qz21de Qz218c Qz22ec Qz1d0d Qz1c28 Qz1f1d Qz1c32 Qz105f Qzd4 Qz3 Qz1a9 Qzde Qzd52 Qz473 Qz1454 Qz1bef Qzf21 Qz18 Qzdf7 Qz5d5 Qz81 Qz11c8 Qz22f1 Qz3107 Qz3105 Qz3111 Qze3 Qz5 Qz670 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac.
Import Qz227b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem load_handler_rows input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word addr ->
(forall u len,instance_segments cache u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r items ->apart_from(instance_segments cache)r) ->
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>load_post x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->P h ->
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->Post t /\Qz30c9.account_snapshot h t bs tx.
Proof.
intros D start Sys At U Pair Work WS Cut Safe Ptr Cell Sep Inner P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Q Run Good.
refine(load_body_rows h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base
Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames _ Q Run Good).
intros x z site args body ls rt v Lex Here En Body _ (Rows & Pl & Marks & Read & hp & H & Bound).
pose proof(proj2(sload_before_get h x (fun _=>True) site args (proj1 M) Logic.I
ltac:(unfold lexical_frame_calls;intros;exact Logic.I) Lex Here))as ->.
pose proof(proj1 Links)as(top & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n top<=scratchStart)in Lim;lia).
pose proof(sload_located_target h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(sload_address_entry x addr args body ls rt (lreach_code _ _ _ _ (proj1 M)Lex) Target Here En)as(-> & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Hit.
destruct(placed_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place & Prefix).
destruct(storage_get_rows input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first kb addr ws cache v prior kbuf address lo items
D Sys (reached_trans _ _ _ _ _ _ At Hit) U Pair Work WS Before After Prefix Place Loc Order
(readable_block_frame x c bs addr eq_refl Read) Arg Lo Hi Buffer (proj2(call_records_frame x c tx msg eq_refl) Marks)
(All _ _ (lreach_reached _ _ _ _ Lex))
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)
Sep Inner Body Cut)as(Snap & _ & Rz & next & Pc & Gaps & Step).
split;[|exact(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx)) Snap)].
split;[exact Rz|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros p len Min Size End;exact(Step hp H p len Min Size ltac:(lia)).
Qed.
End Qz3112.

Module Qz3113.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz21de Qz218c Qz22ec Qz22eb Qz1c32 Qz1f3a Qzd4 Qz3 Qz17c Qz1d10 Qz21e5 Qz21e4 Qz138d Qz1899 Qz189f Qz184e Qz1a9 Qzde Qz127b Qz23 Qz6ad Qz1aac Qz1aad Qzd52 Qz1bef Qz1c2b Qz1d08 Qzf21 Qz18 Qz2ac Qz5d5 Qz8eb Qz81 Qz11c8 Qz54 Qz55 Qz22f1 Qz3107 Qz3108 Qz3112 Qz24b5 Qz2fd9 Qz306c Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz6ac Qz159 Qz22e7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem load_dispatch_rows input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
ws cache kb prior kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->placed_frame_buffer s ev ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->w2n kb+128<=w2n ws ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
cache_record_gaps bs tx msg cache ->
(forall u len,instance_segments cache u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r items ->apart_from(instance_segments cache)r) ->
Qz30c9.account_snapshot s t bs tx /\floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall base,heap_ptr_at s base ->cache_separation_step base cache next.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner Links Target Kb Work WS Floor Before Buffer After Pl Rows Loc Sep Inner.
destruct(receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head & _).
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb0 & Lo & Al & B & Key & Space).
unfold Qz138d.evm_key_name in Key;rewrite Kb in Key;injection Key as <-.
rename Kb into Key.
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached frame_dispatch_call s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
assert(Re:remaining_links s tx)by(split;apply Marks;cbn;tauto).
assert(Result:load_post t bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp /\Qz30c9.account_snapshot s t bs tx).
2:{ destruct Result as((R & next & Pc & Gaps & Step) & Snap).
split;[exact Snap|].
split;[exact R|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros base H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exact Step. }
refine(load_dispatch_return s t ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp
Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Before After (proj2 Pl) _ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(linked_driver_same_data s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(qbb_frame s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal (@globals _ _) E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(function_body guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
split.
- refine(load_handler_rows input ctxt s0 k lower s g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
ws cache prior kbuf address lo items addr hp cm D Site Hit U P Work WS _ Safe _ _ Sep Inner ltac:(lia) ltac:(lia) Before Buffer After Loc _
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order Fg Q Act Flow).
+ rewrite Run;exact Time.
+ change(gas_cell(state_frame g)ev 112=Word cm);rewrite E;exact Ptr.
+ change(gas_cell(state_frame g)cm 32=Word addr);rewrite E;exact Cell.
+ refine(conj (rows_frame_step s g bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E Rows)
(conj (placed_frame_eq s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj (proj2(call_records_frame s g tx msg E) Re)(conj (readable_block_frame s g bs addr E Read)_)))).
exists hp;split;[change(heap_ptr_at(state_frame g)hp);now rewrite E|lia].
- refine(proj1(proj1(proj1(proj1(sload_frame (fun _=>True) g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order Fg
(fun _ _ _ _=>Logic.I) _ (fun _ _ _ _ _ _=>Logic.I) Logic.I Q Act Flow))))).
intros site f args Stack Here x body ls rt o z At (Bank & _) En Body Good.
exact(conj(stack_inv_q _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Bank En Body Good) Logic.I).
Qed.
End Qz3113.

Module Qz3114.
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
Import Qz133c Qz21bc Qz22eb Qz8b7 Qz1d10 Qz189f Qz44f Qz1a9 Qz3d1 Qz8b1 Qz127b Qz23 Qzd52 Qz18 Qz1374 Qz5d5 Qz81 Qz54 Qz22f1 Qz3101 Qz234c Qz3113 Qz2fa5 Qz3068 Qz2faa Qz2fac Qz30bd Qz1981 Qz1377 Qzf0d Qz5 Qz1e Qz22e7.
Import Qz1f4a.
Import Qz248c Qz2488 Qz182f Qzd4.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem load_storage_head input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
placed_frame_buffer s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->caller_table_links s ->lower<=clock t ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets (e & rr & aa & ak & _ & _ & _ & L) Buf Journal Stack (regions & Owned & All) Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(Order & ws & item & WS & Work & Floor & _ & Place & Cache & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as T.
refine(storage_after_cache_read s t bs pl rows n bo arr tx log buf msg fence first _ ws item kb Old _ After (conj Place Cache) Reserved0 _ Back _).
- change(2701132496<=w2n bs)in Sponge;lia.
- exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros address lo items Prev Loc Sep Inner.
exact(proj2(load_dispatch_rows input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
ws item kb first (n2w 0) address lo items D Site Fetch Run X Fr Gap (proj2 L) U P Time Buf (proj1 Old) Links T Key Work WS Floor Before GapKey After
(conj Place Cache) Prev Loc Sep Inner)).
Qed.
End Qz3114.

Module Qz3115.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1ef9 Qz1c09 Qz1f0d Qz20ae Qz20b2 Qz20b1 Qz20c8 Qzd4 Qz17c Qz138d Qz189f Qzd7b Qz1a9 Qz18c6 Qz1376 Qz8b1 Qz127b Qz1321 Qz18 Qz1374 Qz2c Qz2ac Qz81 Qz54 Qz138e Qz5 Qz670 Qz1e Qz159 Qz63.
Import Qz20f7 Qz1f38 Qz1f47 Qz22f1 Qz3068 Qz1c13 Qz1f4a.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

Theorem receipt_log_cache {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first ws item kb:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
reserved_log s bs tx msg fence first ev ->
packet_cache_gap msg s ((ev,rec)::tail) ->
w2n ws+40<=w2n bs ->cache_record_gaps bs tx msg item ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->evaluate(frame_dispatch_call,s)=(None,t) ->
cache_placed t ws bs /\live_cache t ws item.
Proof.
intros M Site Range Fetch N X Buf Arena Ready Res Clear Room Loc Cache Place Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E & _) & _) & (Act & _) & _ & L88).
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & H64 & Gas & Align & _).
pose proof Cache as(Live & _ & _ & hp & old & fresh & warm & Layout & _).
assert(Storage:frame_log_storage s ev l hp (fun a=>w2n a+8<=w2n bs \/
exists base len,cache_regions ws item base len /\contained_word base len a)).
{ destruct(reserved_log_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L88 Res Layout)as(data & count & cap & H & Hi & Vec & Pos & Fit & Low & Top & Gap & _).
pose proof Layout as(_ & _ & _ & F1 & F2 & F3 & F4 & F5 & _).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
assert(Below:forall base len,cache_regions ws item base len ->w2n base+len<=w2n hp).
{ pose proof Live as(h & Hh & _ & _ & Ws & C).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
intros b k I;exact(proj2(proj2(cache_regions_fit s hp ws item Ws C b k I))). }
intros a A.
assert(FitA:w2n a+8<=w2n hp).
{ destruct A as[| (b & k & I & W)];[lia|specialize(Below b k I);unfold contained_word in W;lia]. }
split;[exact FitA|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & _).
destruct A as[|(b & k & I & W)];[lia|].
unfold contained_word in W;destruct I as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b k Seg)))as[High|End];[|lia].
assert(Alloc:packet_allocations s ev data (8*cap)).
{ right;exists l,cap;exact(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Clear ws item Live ev rec (or_introl eq_refl) data (8*cap) Alloc b k Seg High).
unfold segment_apart in Clear;lia. }
destruct(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as(_ & Bs & Ts & Keep & _ & stop & Ptr & Al & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
split.
- refine(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros x _ Bound;apply Keep;now left.
- destruct Live as(h & H & _ & _ & Low & C).
pose proof(proj1 Layout)as H0;unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp stop ws item C (proj1 Bounds) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
+ intros base len a R W;apply Keep;right;exists base,len;auto.
Qed.
End Qz3115.

Module Qz3116.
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
Import Qz1c09 Qz1f38 Qz21ab Qz8b7 Qz1d10 Qz44f Qz184e Qzd52 Qz22f1 Qz3068 Qz30b6 Qz306a Qz3115 Qz303a Qz20b4 Qz1682 Qz20b0 Qz20f8 Qz1da Qz1c13 Qz1321 Qz670 Qz21bc Qz20ad.
Import extra.
Import ListNotations.
Import Qz1f4d Qz306b.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem log_storage_head input ctxt s0 k (en u:S) root stack ev rec tail l op bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
current_chain en ev rec tail ->reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->reserved_log en bs tx msg fence first ev ->
receipt_order en ->w2n log+journal_bytes<=w2n tx ->
evaluate(frame_dispatch_call,en)=(None,u) ->observed_equal en u ev rec ->
preserves_regions en u bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first en ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion en u.
Proof.
intros D start M Site Range Fetch N X Chain C Buf Arena Ready Res Order After Call Obs Move Old.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(initialized_dispatch_key_bounds input ctxt s0 k en D Site)as(block & kb & Low & Al & B & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & item & W & _ & _ & Loc & Place & Cache & Sep).
pose proof Cache as(Live & _ & _ & hp & old & fresh & warm & Lay & _).
pose proof Lay as(Ptr & _ & Hi & _).
destruct(receipt_order_log en ev rec tail l Order Chain X)as(Tail & Big).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_ & Pen & _ & L).
destruct(copy_cells en ev Buf Arena (Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
assert(Origin:log_range_origin en u ev rec tail l hp).
{ refine(log_dispatch_range start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
intros x more Eq Rtx Px.
assert(Top:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Eq;exact Ptr).
assert(Lx:gas_cell x ev 88=panSem.Word l)by(change(gas_cell(state_frame x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:log_tail_apart x ev tail)by(change(log_tail_apart(state_frame x)ev tail);rewrite Eq;exact Tail).
exact(reserved_frozen_log x ev rec tail l bs tx msg fence first hp more Px Lx
(reserved_log_transfer en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
assert(Room:w2n ws+40<=w2n bs).
{ specialize(Sep ws 40(or_introl(conj eq_refl eq_refl)));unfold segment_apart in Sep;lia. }
destruct(receipt_log_cache start en u root stack ev rec tail l op bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item kb
M Site Range Fetch N X Buf Arena Ready Res (proj1(proj2(proj2 Old)) C) Room Loc Cache Place Call)as(Pl & Li).
split.
2:{ refine(cache_motion_witness en u ws item item Live Li _).
intros base T b len _ _ _ Clear;exact Clear. }
refine(proj1(storage_rows_growing en u bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _)).
- intros w q Curr _ _.
destruct(live_cache_unique en ws item w q Live Curr)as(-> & ->).
exact(conj Li Pl).
- intros address lo items Rows Clear.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(log_rows_storage en ev rec l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm items
(proj1 Pen) L Res Lay After Ext (Clear C ev rec (or_introl eq_refl)))as Storage.
pose proof(dispatch_counter_frame en u _ Men Fetch (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(log_rows_post en u ev rec bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J _).
exact(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
- intros _ p r I b len Item.
pose proof Origin as(St & _ & stop & Top & _).
pose proof(log_packet_segments en u ev rec tail l hp stop root stack _ Chain N X Obs Top Origin Big
(chain_regions_seed en ev rec tail Chain))as More.
destruct(More ev rec tail (chain_regions_exit en u ev rec tail root stack Chain N (proj1(proj1 St)) Obs) p r I b len Item)as[Prev|(Fresh & _)].
+ left;exact(conj C Prev).
+ right;intros base A;unfold heap_ptr_at in A,Ptr;rewrite Ptr in A;injection A as <-;exact Fresh.
Qed.

Theorem log_storage_iteration input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
banked_buffer_head start x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
guest_arenas x ->copy_ready a ->w2n log+journal_bytes<=w2n tx ->
evaluate(frame_dispatch_call,a)=(None,u) ->preserves_regions a u bs tx msg fence first ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y.
Proof.
intros D start M Site Hit Fetch Begin End Time
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Floor & Own & Order & Store) Arena Ready After Call Move.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E1 & R1 & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(packet_owner_reserved start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Begin;exact Buf).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Begin;exact Arena).
pose proof(receipt_order_frame x a Begin Order)as Oa.
destruct(receipt_order_log a ev rec tail l Oa C Xa)as(Tail & Big).
destruct(packet_log_dispatch start a u root stack ev rec tail l (w2n op) bs tx msg fence first
M Site Range Fetch (path_mapped _ _ _ _ M Site) Nest Xa C R Ba Aa Ready
(reserved_log_transfer x a bs tx msg fence first ev Begin (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
Tail Big (packet_stack_frame x a msg Begin Floor)(packet_owner_frame x a bs tx msg fence first Begin Own) Oa Call)
as(Xu & Obs & NewFloor & NewOwner & Ou).

enough(Post:storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion a u).
{ exact(conj(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Begin End Time Nest Spill Launch Xu Obs (proj1 Post))(cache_motion_frame x a u y Begin End (proj2 Post))). }
exact(log_storage_head input ctxt s0 k a u root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log buf msg fence first
D M Site Range Fetch Nest Xa C R Ba Aa Ready
(reserved_log_transfer x a bs tx msg fence first ev Begin (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
Oa After Call Obs Move (storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Begin (Store ev rec tail Chain))).
Qed.
End Qz3116.

Module Qz3117.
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
Import Qz1c5b Qz2ef Qz1c6 Qz1c13 Qz2409 Qz2180 Qz1f38 Qz2244 Qz22eb Qz2402 Qz1c32 Qz3 Qz1 Qz25c2 Qz450 Qz44f Qz184e Qz1a9 Qz23 Qzd52 Qz12bc Qz18 Qz186f Qze7 Qz2ac Qz5d5 Qz64 Qz81 Qz11c8 Qz54 Qz30f7 Qzbfc Qz906 Qz203d Qze3 Qz5 Qzab5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Lemma reached_resident_rows input ctxt s0 k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Map Root U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qze3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) GE). }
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
pose proof Tb as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.

Theorem dispatch_account_storage input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_key bs tx msg fence first s key ->has_word s(strlit "addr")key ->
let R:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
R s ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->R t /\cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge Before After Ix key Key Addr R Rows Prefix Placed.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(dispatch_account_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P Run Time Work Sponge key)as Cache.
destruct(readable_key_reads bs tx msg fence first s key Key (proj2(proj2 Ix)))as[Sep|Resident].
- assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
pose proof(key_facts_of_lookup s bs tx key (proj2(proj2 Ix))Mode)as Pair.
split;[|exact(Cache (or_introl Pair) Addr Prefix Placed)].
exact(get_account_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D Root U P Run Time Sponge Before After key (proj1 Pair)(proj2 Pair) Addr Rows).
- split;[|exact(Cache (or_intror Resident) Addr Prefix Placed)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz23.declaration_domain guestAst _ initial D)).
exact(reached_resident_rows input ctxt initial k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items key ret
D M Root U P Rows Before After Sponge (proj1 Resident)(proj2 Resident) Addr Run Time).
Qed.
End Qz3117.

Module Qz3118.
Import Qze93.
Import Qz30d7 Qz30f5 Qz30cb Qz30c9 Qzd65.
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
Import Qz1f0d Qz1f0c Qz1c13 Qz1f38 Qz20f7 Qz22eb Qz1f0e Qz2559 Qz217d Qz1c32 Qz3 Qz24fa Qz1899 Qz188a Qz1889 Qz44f Qz184e Qz1a9 Qzde Qz1c5a Qz1c23 Qz23 Qzd52 Qz12bc Qz473 Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz2e7a Qz24f9 Qz2e79 Qz5d5 Qz81 Qz11c8 Qz54 Qz55 Qz3117 Qze3 Qz5 Qz1cf9 Qz2f02 Qz1e Qz1577 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem self_dispatch_with_snapshot input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let R:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->cache_placed a ws bs ->C a ->(R u /\cache_placed u ws bs /\C u) /\ Qz30c9.account_snapshot a u bs tx.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(executing_stack_floor a ev rec St)as Floor.
set(Inv:=fun x=>R x /\cache_placed x ws bs /\C x /\executing_stack_state x ev rec /\Qz30c9.account_snapshot a x bs tx).
assert(Same:forall x y,state_frame y=state_frame x ->Inv x ->Inv y).
{ intros x y F (Ry & Place & Cc & Stack & Snap).
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Ry)|].
split;[exact(cache_placed_eq x y ws bs F Place)|].
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[|exact(account_snapshot_frame a x y bs tx F Snap)].
exact(executing_stack_data x y ev rec (f_equal (@memory_globals _) F) Stack). }
assert(BodyStep:forall h t r,reached frame_dispatch_call a (function_body guestFn_op_selfbalance) h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->Inv t).
2:{ assert(Return:R u /\dispatch_snapshot a bs pl rows n bo arr tx log builder msg fence first u /\ startup_stack u ev rec).
{ refine(placed_rows_dispatch _ (dispatch_snapshot_keep a bs pl rows n bo arr tx log builder msg fence first)
frame_dispatch_call a a u ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
(or_introl eq_refl) (reached_root _ _) Fetch M Fr Gap Floor Before After _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(H & _ & _ & X & Snap).
pose proof H as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(conj H(conj (conj RM Snap)(proj1 X))). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(simple_placed_cache frame_dispatch_call a a u 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) (reached_root _ _) Fetch M Fr Floor Gap _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(_ & L & H & X & _);exact(conj(proj1 X)(conj L H)). }
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Same a h E(conj Rows(conj Placed(conj Cache(conj St(account_snapshot_start a bs tx))))))as I.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }
refine(selfbalance_fee_body frame_dispatch_call a h t ev cm target r
Inv At Mh Fr Range Ptr Name (fun x Q=>proj1(proj1(proj1(proj2(proj2(proj2 Q)))))) Same _ _ I Body Good).
- intros stmt x y o fuel Check Mx (Ry & Place & Cc & Stack & Snap) Call Flow.
pose proof(proj1 Stack)as Sx.
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr Sx Call Flow Before After Ry)|].
split.
{ apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Place).
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_ & _ & Keep).
pose proof Cc as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia. }
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr Sx Call Flow Cc)|].
split.
2:{ destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans a x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) Dom Byte _)).
intros addr _ End _ _;exact(Keep addr End). }
exact(executing_stack_phrase stmt x y ev rec fuel o Check Mx Fr Sx (proj1(proj2 Stack))(proj2(proj2 Stack))Call Flow).
- intros en z v Site (mid & Fee & Eq) Arg (Ry & Place & Cc & Q & Snap) Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1(proj1(proj2(proj2(proj2 I)))))) Fr Fee Eq)as Outer.
pose proof(outer_trans a h en ev(outer_data a h ev(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1 Q))as Ae.
destruct(All)as(Dom & B & Keys & Words).
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(lookup_indexes_frame a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[resident _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact resident. }
destruct(executing_scratch_ptr en ev rec Q)as(sp & Sp & Bound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Get)as Time.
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
pose proof(executing_stack_high_keys en z ev rec Fr Gap Gk High Q)as Stack.
destruct(dispatch_account_storage input ctxt s0 k a en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items
D Root Site U P Get ltac:(lia) Work Sponge Before After (proj2 EnIx) target
(readable_key_regions bs tx msg fence first h en target Pass Key) Arg Ry Cc Place)as(New & Pl & Ca).
refine(conj New(conj Pl(conj Ca(conj Stack(account_snapshot_trans a en z bs tx Snap _))))).
exact(get_account_snapshot input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get
ltac:(lia) Sponge (proj2 EnIx) target (readable_key_regions bs tx msg fence first h en target Pass Key) Arg).
Qed.

Theorem self_dispatch_storage input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let R:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->cache_placed a ws bs ->C a ->R u /\cache_placed u ws bs /\C u.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
exact(proj1(self_dispatch_with_snapshot input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items
D U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work Rows Placed Cache)).
Qed.
End Qz3118.

Module Qz3119.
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
Import Qz21bc Qz1c09 Qz1f38 Qz21ab Qz22eb Qz8b7 Qz1d10 Qz189f Qz44f Qz184e Qz1a9 Qz3d1 Qzd52 Qz1374 Qz5d5 Qz81 Qz54 Qz22f1 Qz234c Qz2fd9 Qz3067 Qz2fa5 Qz3118 Qz3068 Qz30b6 Qz2faa Qz2fac Qz1981 Qz1377 Qze97 Qzf0d Qz5 Qz1e Qz22e7.
Import Qz1f4a.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem self_storage_head input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
caller_table_links s ->lower<=clock t ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets R Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as((_ & Top) & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first R Links ltac:(lia))as Ix.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as T.
assert(Step:forall address lo items,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items /\
cache_placed t ws bs /\live_cache t ws item).
{ intros address lo items Prev.
destruct(self_dispatch_storage input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item kb first (n2w 0) address lo items
D U P Site Fetch Run Time (proj1 X) Fr Gap Ix T Sponge Before After Work Prev Place Cache)as(Post & Pl & Live & _).
exact(conj Post(conj Pl Live)). }
refine(storage_rows_motion s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q (proj1 Cache) Curr)as(-> & ->).
destruct Old as(_ & _ & _ & address & lo & prior & _ & Hist & Fl & _).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items & Prev & _).
destruct(Step address lo items Prev)as(_ & Pl & Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End Qz3119.

Module Qz311a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import Qz2f01 BBCopy Qz21bc Qz1f4d Qz1893 Qz189f Qz1a9 Qz4a Qz1b4 Qzde Qz1376 Qz3d1 Qz127b Qzf46 Qzf Qz1374 Qz136c Qz1b42 Qz81 Qz54 Qz55 Qz303c Qz248c Qz306b Qz3068 Qz1981 Qz1377 Qz5 Qz1e Qz1375.
Import extra.
Import ListNotations.
Import Qz1f4a Qz205d Qzf64 Qzd4.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma active_header_back (a out:S) ev rec:
frame_record ev ->full_packet a ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,packet_allocations out ev b len ->packet_allocations a ev b len.
Proof.
intros (Pf & Roof & _) Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply frame_slot_offset;lia).
intros b len [Del|(l & cap & S0 & D & Size & Rest)].
2:{ assert(Keep88:gas_cell out ev 88=gas_cell a ev 88).
{ apply K;[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite Keep88,Slot in S0;injection S0 as <-.
assert(KeepV:forall i,List.In i [0;8;16] ->gas_cell out v i=gas_cell a v i).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;auto]|].
rewrite Off by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
rewrite KeepV in D by(cbn;tauto);rewrite KeepV in Size by(cbn;tauto).
right;exists v,cap;auto. }
left.
refine(relocated_back_five a out ev tab b len Name _ _ Del).
- apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma stationary_back (a u:S) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
observed_equal a u ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory u x=memory a x) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations u p b len ->packet_allocations a p b len.
Proof.
intros Nest Xa Obs Keep p r I b len Rs.
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
destruct I as[Pair|I].
- injection Pair as <- <-;exact(active_header_back a u ev rec Fe (proj1(proj1(proj2 Xa))) Keep b len Rs).
- pose proof(proj1(proj2 Xa))as Ps.
destruct(nested_records_above _ _ _ _ _ Nest p r I)as(Above & Fr).
pose proof Ps as(_ & Tl & _).
refine(parked_allocations_high a u ev p r _ Fr Above (Tl p r I) b len Rs).
intros addr HighAddr;apply Obs;split;[right;exact HighAddr|].
intro Ex;subst addr;rewrite frame_slot_offset in HighAddr by(pose proof(w2n_lt r);lia);lia.
Qed.

(* Account reads and storage instructions that do not switch frames
   need only preserve the storage records of the same chain. *)
Theorem stationary_storage (start head x y a u:S) lower bs pl rows n bo arr tx log buf msg fence first Live Covered (op:word 8):
packet_stationary_step start head lower bs tx msg fence first Live Covered ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
preserves_regions a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) ->Covered(w2n op) ->
banked_buffer_head start x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
(forall root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) ->current_chain x ev rec tail ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first a ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations u p b len ->packet_allocations a p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion a u) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y.
Proof.
intros Step Past On Time Lx Entry End Le Visit Fetch Call Low Move Copy Byte
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Old & Owned & Order & Store) Rule.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l & X) & _).
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Old Owned))as Res.
destruct(Step x Past On Time Lx a u op Entry Visit Fetch Call Low Move Copy root stack ev rec tail l Nest Cx Res Xa Buf Byte)as(Xu & Obs & Keep).
enough(Post:storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion a u).
{ exact(conj(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Le Nest Spill Launch Xu Obs (proj1 Post))(cache_motion_frame x a u y Entry End (proj2 Post))). }
refine(Rule root stack ev rec tail l Nest Cx Xa _ _ _
(stationary_back a u root stack ev rec tail l Nest Xa Obs Keep)).
- change(placed_frame_buffer(state_frame a)ev);now rewrite Entry.
- exact(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 Res ev rec tail Cx)).
- exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx)).
Qed.
End Qz311a.

Module Qz311b.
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
Import Qz22eb Qz2559 Qzd4 Qz24fa Qz188a Qz1889 Qz1a9 Qz4a Qzde Qz1c5a Qz1c23 Qz23 Qz12bc Qz1aff Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz2e7a Qz24f9 Qz2e79 Qz5d5 Qz81 Qz55 Qz2476 Qze3 Qz5 Qz1cf9 Qz2f02 Qz1e Qz1895 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem selfbalance_placement input ctxt s0 k lower (a u:S) ev rec l bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
placeP a ev rec l ->placeP u ev rec l.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Pl.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(simple_place_dispatch a u ev rec l 71 (or_introl eq_refl) Fetch M Fr Gap _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(placeP_data a h ev rec l (f_equal (@memory_globals _) E) Pl)as I.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }
refine(selfbalance_fee_body frame_dispatch_call a h t ev cm target r
(fun x=>placeP x ev rec l) At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>placeP_data x y ev rec l (f_equal (@memory_globals _) Eq)) _ _ I Body Good).
- intros stmt x y o fuel Check Mx (X & Placement & Log) Step Flow.
exact(conj(executing_stack_phrase stmt x y ev rec fuel o Check Mx Fr (proj1 X)
(proj1(proj2 X)) (proj2(proj2 X)) Step Flow)
(stack_phrase_placement stmt x y ev rec l fuel o Check Mx Fr Gap X Placement Log Step Flow)).
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1(proj1 I))) Fr Fee Eq)as Outer.
pose proof(outer_trans a h en ev(outer_data a h ev(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom & B & Keys & Words).
destruct(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(lookup_indexes_frame a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & Bound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Get)as Time.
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
assert(Same:forall i,i<=232 ->gas_cell z ev i=gas_cell en ev i).
{ intros i Small;unfold gas_cell;apply High.
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+ intros base cap B0 C0;rewrite Same in B0,C0 by lia;exact(proj1(proj2 Q)base cap B0 C0).
+ rewrite Same by lia;exact(proj2(proj2 Q)).
Qed.
End Qz311b.

Module Qz311c.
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
Import Qz21bc Qz2228 Qz2473 Qz22eb Qz1893 Qz189f Qz1a9 Qzde Qz127b Qz23 Qz12bc Qz18 Qz1374 Qz2c Qz136c Qz2ac Qz5d5 Qz81 Qz2f8e Qz311b Qz1981 Qz1377 Qz5 Qz670 Qz2f02 Qz1e.
Import Qz4f Qz44f Qz1ef4.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem packet_selfbalance input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
w2n sponge_frontier<=w2n bs ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Fetch Run Time X Fr Gap Ix T Nest Buf C Move Sponge.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Hp & _ & Lim & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(selfbalance_placement input ctxt s0 k lower s t ev rec l bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T (conj St Place))as Post.
destruct(selfbalance_light input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Buf Fr Gap Ix T)as((_ & Obs) & _).
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
exact(selfbalance_cell input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live (or_introl Above)). }
assert(Heap:(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x)).
{ intros p r I b len Item addr Cell.
destruct C as(owns & R & O).
destruct(O p r I b len Item)as(Own & Big).
pose proof R as(hp0 & _ & _ & _ & _ & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len Own)as(_ & _ & Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold contained_word in Cell;change(w2n heap_limit)with scratchStart in Cap;lia).
destruct(below_slot s ev rec addr Fr Gap St LowWord)as(Clear & Hand & Live).
refine(selfbalance_cell input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live (or_intror(or_intror(conj Sponge _)))).
exists owns,b,len;exact(conj R(conj Own(conj Big Cell))). }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz311c.

Module Qz311d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz182f Qz1e6f Qz1b4 Qz127b Qz189a Qz1da Qz1374 Qz81 Qzf19 Qz54 Qz303c Qz3045 Qz1377 Qze97 Qz5.
Import Qz311c Qz2fac Qz2fa5 Qz2faa Qz234c Qz2fd9 Qz22e7 Qz24eb Qz8f2 Qz22eb Qz44f Qzf0d Qz5d5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma stationary_join (start head:S) lower bs tx msg fence first Live (A B:N->Prop):
packet_stationary_step start head lower bs tx msg fence first Live A ->
packet_stationary_step start head lower bs tx msg fence first Live B ->
packet_stationary_step start head lower bs tx msg fence first Live (fun v=>A v \/B v).
Proof.
intros Left Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf [Hit|Hit].
- exact(Left x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
- exact(Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
Qed.

Lemma packet_self_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->w2n sponge_frontier<=w2n bs ->
receipt_root_query head msg owns ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\caller_table_links x) ->
packet_stationary_step start head lower bs tx msg fence first
(fun x=>Live x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) (fun v=>v=71).
Proof.
intros D start U P Bound (_ & _ & _ & Limit & _) Sponge Query Tables x Prefix Enabled TimeX (LiveX & Keys & Targets) a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x LiveX)as(Rt & R & Links).
pose proof(receipt_lookup_indexes x bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(packet_selfbalance input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D U P Site Fetch Run Time X Fr Gap (lookup_indexes_frame x a _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(readable_target_frame bs tx msg fence first x a ev Eq Target) Nest _ _ Move Sponge).
- change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(reservedRows & ResTables & All).
exists reservedRows;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq reservedRows ResTables)|].
intros p r I b len Item;apply(All p r I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item.
Qed.
End Qz311d.

Module Qz311e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz182f Qz1e6f Qz1b4 Qz127b Qz189a Qz1da Qz1374 Qz81 Qzf19 Qz54 Qz303c Qz3045 Qz1377 Qze97 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_tstore_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
packet_stationary_step start head lower bs tx msg fence first Live (fun v=>v=93).
Proof.
intros D start (Before & Bo & Arr & Tx & _) Journal Tables x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Journal x (buffer_prefix_reached head x Prefix))as(J & Cap).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Gl:globals a=globals x)by exact(f_equal (@globals 64 _) Eq).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(packet_tstore_ready input ctxt s0 k a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap (runtime_msg_state_frame x a _ _ _ _ _ _ _ _ _ _ _ _ Eq (Tables x LiveX))
Before ltac:(lia) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Nest _ _ Move).
- change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq owns R)|].
intros p r I b len Item;apply(All p r I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item.
Qed.
End Qz311e.

Module Qz311f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b7 Qz1e6f Qz44f Qz1b4 Qz1da Qz5d5 Qz81 Qz304b Qz3061 Qz234c Qz3040 Qz2478 Qz311d Qz311e Qz303c Qz3067 Qz306b Qz3068 Qz24b2 Qz2faa Qz2fac Qze97 Qzf0d Qz5 Qz1e Qz8f2 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition steady_byte (v:N):=(v=93 \/v=71) \/(account_packet_byte v \/v=84).

Section Steady.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
Definition steady_input x:=Live x /\
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x /\
storage_chains bs pl rows n bo arr tx log buf msg fence first x.
Definition steady_live x:=steady_input x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x.

(* The input chain supplies the SLOAD site directly. There is no
   assumption on the clock at the output beyond the current cutoff. *)
Lemma steady_load lower:
load_packet_site start head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first steady_live.
Proof.
intros x Past On Time ((Lx & (_ & _ & _ & J) & Store) & _) a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Eq (Store ev rec tail Chain))
as(Owner & Loc & High & Write).
destruct(access_registered a _ bs pl rows n bo arr tx log buf msg fence first 84 Owner Loc
(fun r w i c p v h b n d=>High r w i c p v h b n(or_introl d))
(fun _=>R) (fun E=>False_rect _ ltac:(discriminate E)))as[(ws & item & W & B & P & _)|(Read & _)].
- exact(load_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P (proj1(J Past Lx a Eq)) R).
- exact(Read eq_refl).
Qed.
End Steady.

Theorem steady_packet input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->w2n sponge_frontier<=w2n bs ->
receipt_root_query head msg owns ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
packet_stationary_step start head lower bs tx msg fence first
(steady_live start head bs pl rows n bo arr tx log buf msg fence first Live) steady_byte.
Proof.
intros D start U P Bound Geo Front Query Journal Tables.
set(Active:=steady_live start head bs pl rows n bo arr tx log buf msg fence first Live).
set(builder:=BuilderKeyBuffer buf).
refine(stationary_join start head lower bs tx msg fence first Active (fun v=>v=93 \/v=71) (fun v=>account_packet_byte v \/v=84)
(stationary_join start head lower bs tx msg fence first Active (fun v=>v=93) (fun v=>v=71)
(packet_tstore_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor Active D Geo Journal
(fun x H=>proj1(proj2(Tables x (proj1(proj1 H))))))
(packet_self_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns
(steady_input start head bs pl rows n bo arr tx log buf msg fence first Live) D U P Bound Geo Front Query
(fun x H=>Tables x (proj1 H))))
(stationary_join start head lower bs tx msg fence first Active account_packet_byte (fun v=>v=84)
(packet_account_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _)
(packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _
(steady_load start head bs pl rows n bo arr tx log buf msg fence first Live lower)))).
- intros x Past On Time ((Lx & (_ & _ & _ & J) & _) & _) a Eq.
destruct(J Past Lx a Eq)as(_ & Base & _ & _ & Act & Core & _).
exact(conj Base(conj Act Core)).
- intros x Past On Time ((Lx & (_ & _ & _ & J) & _) & _) a Eq.
destruct(J Past Lx a Eq)as(_ & _ & _ & _ & Act & _);exact Act.
Qed.
End Qz311f.

Module Qz3120.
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
Import Qz1c09 Qz21ab Qz1cfe Qz216d Qz8b7 Qzd52 Qz30b7 Qz308e Qz30b5 Qz159.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma motion_same_tail {F}(s x y:state 64 F) ws item:
live_cache x ws item ->live_cache y ws item ->cache_motion s x ->cache_motion s y.
Proof.
intros X Y Prior hp w old post H A B.
destruct(live_cache_unique y ws item w post Y B)as(-> & ->).
exact(Prior hp _ _ _ H A X).
Qed.

Lemma motion_operand (s x y:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap x y ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
cache_motion s x ->
store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion s y.
Proof.
intros Before After Op Pre Prior.
split;[exact(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
destruct Pre as(_ & item & address & inner & (Place & Prefix) & _).
pose proof Prefix as((hp & H & A & Cap & _) & _).
destruct Op as(G & D & Byte & K).
refine(motion_same_tail s x y ws item (proj1 Prefix) _ Prior).
refine(proj1(proj2(cache_heap_step x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _))).
- unfold heap_ptr_at;now rewrite G.
- intros;now rewrite G.
- intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
Qed.
End Qz3120.

Module Qz3121.
Import Qz30f5 Qzf19.
Import Qz30c9 Qz30cb Qzd65.
Import Qz1684.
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
Import Qz1ef9 Qz1f0c Qz20f7 Qz1f0e Qz1c32 Qz8b7 Qz3 Qz17c Qz1 Qz1a9 Qzde Qzd52 Qz473 Qz2307 Qz18 Qz2c Qz10 Qze93 Qz81 Qz54 Qz55 Qz308e Qz1576 Qz165f Qz1828 Qz5 Qz1c5c Qzc.
Import Qz30b7 Qz1c13 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* The setter may add a new inner table. Choose the row witnesses at
   handler exit, then hold them fixed for the dispatch epilogue. *)
Theorem history_floor_store_return (s t:S) ev rec bs pl rows n bo arr tx log buf msg fence first address lo:
let builder:=BuilderKeyBuffer buf in
let I:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\Qz30c9.account_snapshot s x bs tx in
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame y) ->
I y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Body Call.
set(en_d:=dispatch_entry s(n2w 85)).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,state_frame z=state_frame y /\I y /\startup_stack y ev rec).
{ assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(handler_exception_gen frame_dispatch_call s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl (fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((prior & (rn & inner & Data) & Bound) & Snap) & Stack).
pose proof Data as(_ & _ & _ & _ & RM & _).
pose proof(runtime_msg_state_frame y z _ _ _ _ _ _ _ _ _ _ _ _ SF RM)as Rz.
destruct(rows_dispatch_call bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo inner Before After (dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first) (dispatch_snapshot_keep s bs pl rows n bo arr tx log builder msg fence first) s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(rows_frame_step y z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo inner Before After SF (ex_intro _ prior(conj(ex_intro _ rn Data)Bound)))|];
split;[exact(conj Rz(account_snapshot_frame s y z bs tx SF Snap))|
exact(startup_stack_data y z ev rec (f_equal (@memory_globals _) SF) Stack)]) Call)
as((next & (count & RowsNext) & LowNext) & (_ & Finish) & _).
split;[|exact Finish].
exists next;split;[exists count,inner;exact RowsNext|exact LowNext].
Qed.
End Qz3121.

Module Qz3122.
Import Qz1cfe Qz9d.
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
Import Qz1d09 Qz1f13 Qz20f7 Qz22ee Qz212c Qz212f Qz2144 Qz2130 Qz1c46 Qz2151 Qz8b7 Qz3 Qz3e4 Qzde Qzd52 Qz473 Qz1b3d Qz18 Qzdf7 Qz31e Qz81 Qz308e Qz30b5 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Import Qz30b7 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_bundle_flow_with (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r (J:state 64 HostMemory.HostMemory->Prop):
let I:=fun x=>(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion h x) /\J x in
(forall x y,operand_heap x y ->J x ->J y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52 ->
J x ->J y) ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t.
Proof.
intros I Operand Buffer M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(sstore_flow h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op ((Pre & Motion) & Aux);split;[|exact(Operand x y Op Aux)].
exact(motion_operand h x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre Motion).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as((Pre & Motion) & Aux).
destruct Pre as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_slot_below_block x ws bs item (proj1 Prefix) Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
2:{ destruct Eff as[S|W];[|exact(Buffer x z G D B W Aux)].
refine(Operand x z (conj G(conj D(conj B _))) Aux).
intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia. }
destruct Eff as[S|W].
+ refine(motion_operand h x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj G(conj D(conj B _))) (conj RT _) Motion).
* intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia.
* exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+ destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B (or_intror W))as(_ & _ & _ & _ & Post).
split;[|exact(motion_same_tail h x z ws item (proj1 Prefix)(proj1 Post)Motion)].
split.
* refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj (conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(evm_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner kb
K88 ltac:(lia) Before After G D B Early Rows).
++ exact(key_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner
(proj1 Order) Gap After G D B Block Rows).
Qed.
End Qz3122.

Module Qz3123.
Import Qz30c9 Qz30cb Qzd65.
Import Qz3122 Qz1684 Qz184e.
Import Qz1cfe Qz9d.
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
Import Qz1d09 Qz1f13 Qz20f7 Qz22ee Qz212c Qz212f Qz2144 Qz2130 Qz1c46 Qz2151 Qz8b7 Qz3 Qz3e4 Qzde Qzd52 Qz473 Qz1b3d Qz18 Qzdf7 Qz31e Qz81 Qz308e Qz30b5 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Import Qz30b7 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_floor_store_flow (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r address lo:
let J:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo /\Qz30c9.account_snapshot h x bs tx in
let I:=fun x=>(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion h x) /\J x in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t.
Proof.
intros J I M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(store_bundle_flow_with h t ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r J _ _
M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time).
- intros x y Op ((reg & (rn & items & Facts) & Bound) & Snap).
split.
2:{ pose proof Facts as(_ & _ & _ & _ & RM & _).
pose proof Op as(_ & D & B & W).
refine(account_snapshot_trans h x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) RM (fun _ _ R=>R) D B _)).
intros p Min End _ Safe;exact(W p End). }
destruct(operand_rows x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items
Before After Op (ex_intro _ reg(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Low).
exists next;split;[exists count,items;exact Result|exact Low].
- intros x y G D B W ((reg & (rn & items & Facts) & Bound) & Snap).
split.
2:{ pose proof Facts as(_ & _ & _ & _ & RM & _).

refine(account_snapshot_trans h x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) RM (fun _ _ R=>R) D B _)).
intros p Min End _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe (proj1 Order) Gap);lia. }
assert(Post:floored_rows y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items).
{ destruct W as[Early|Block].
- exact(evm_buffer_rows x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items kb
K88 ltac:(lia) Before After G D B Early (ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))).
- exact(key_buffer_rows x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items
(proj1 Order) Gap After G D B Block (ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))). }
destruct Post as(next & (count & Result) & Low).
exists next;split;[exists count,items;exact Result|exact Low].
Qed.
End Qz3123.

Module Qz3124.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz182f Qz1f3a Qz2151 Qz8b7 Qzef6 Qzf0c Qz3 Qzde Qzd52 Qz18 Qzdf7 Qz3104 Qz308e Qz5 Qz8f2 Qz6ac.
Import Qz30b7 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma store_warm_bundle (c t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws kb X:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin c ->cache_motion origin t).
Proof.
intros M Fr Ev Sk Car Links Order K88 Fit Before Gap After Run
(RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep).
pose proof(proj1(cache_slot_below_block c ws bs item (proj1 Prefix) Place))as Low.
destruct(load_warm_rows c t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev fl a b v ws item kb first(n2w 0)address(w2n tx)inner
M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run)
as(_ & Next & Cache & Placed & _ & Keep & _).
split;[|intro origin;exact(motion_same_tail origin c t ws item (proj1 Prefix)(proj1 Cache))].
split;[exact(Keep X RT)|].
exists item,address,inner;exact(conj(conj Placed Cache)(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End Qz3124.

Module Qz3125.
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
Import Qz1c13 Qz8b7 Qz3 Qzf18 Qz1531 Qzde Qz11ff Qzd52 Qzf21 Qz18 Qzdf7 Qz2ac Qz31e Qz81 Qz22ef Qz308e Qz30b5 Qz3124 Qz5 Qz1010 Qz8f2 Qz6ac.
Import Qz30b7 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_warm_site (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz81.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin x ->cache_motion origin z).
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
refine(store_warm_bundle e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v ws kb X
Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order
Low Fit Before Gap After Run _).
exact(store_operand x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
Qed.
End Qz3125.

Module Qz3126.
Import Qz30c9 Qz30cb Qzd65.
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
Import Qz1c13 Qzf18 Qz1531 Qz11ff Qzf21 Qz2ac Qz31e Qz81 Qz22ef Qz30b5 Qz3124 Qz1010.

Import Qz182f Qz1f3a Qz2151 Qz8b7 Qzef6 Qzf0c Qz3 Qzde Qzd52 Qz18 Qzdf7 Qz3104 Qz308e Qz5 Qz8f2 Qz6ac.
Import Qz30b7 Qz3120.
Import Qz1684 Qz3125.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_floor_warm_site (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz81.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall address lo,
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
floored_live z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\Qz30c9.account_snapshot x z bs tx.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
intros address lo Live.
destruct(floored_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)
as(prior & (rn & items & Facts) & Bound).
destruct(store_operand x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre)
as(_ & item & _ & _ & (Place & Current) & _).
pose proof(proj1(cache_slot_below_block e ws bs item (proj1 Current) Place))as Small.
destruct(load_warm_rows e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws item kb first(n2w 0)address lo items
Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order Current Small Place
Low Fit Before Gap After (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Run)
as(Snap & (next & (count & Result) & Floor) & _).
split;[|exact(account_snapshot_trans x e z bs tx
(account_snapshot_frame x x e bs tx eq_refl(account_snapshot_start x bs tx)) Snap)].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
End Qz3126.

Module Qz3127.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c13 Qz182f Qz212c Qz212f Qz2144 Qz2130 Qz1c32 Qz3 Qz3e4 Qzde Qzd52 Qz1454 Qz1b3d Qzf21 Qz18 Qzdf7 Qz31e Qz129a Qz54 Qz249a Qz247b Qz24b0 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem tracked_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
I h ->forall x site args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
I (set_locals ls(dec_clock x)).
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After I Init x site args ls Lex Here.
assert(Move:forall u z,state_frame z=state_frame u ->I u ->I z).
{ intros u z E ((Ix & prior & address & lo & items & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame u z bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E Rows).
- exact(setter_mode_keep u z bs tx msg fence first origin (preserve_reservations_frame u z bs tx msg fence first E) Q). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Whole:lexical_frame_calls opcode h I original_calls).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
pose proof(Move (state_frame u) u eq_refl Pre)as Ready.
apply(Move z (state_frame z) eq_refl).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active Visit))Ev)as E.
destruct(prefix_effect h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E (All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin u z
Low Fit Order Gap After G D B _ (proj1 Ready)(proj2 Ready)).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply bool_decide_spec in Warm;subst f.
exact(setter_warm_site h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin
q argv bdy ls0 rt v M Links Ev Fr Kb Low Fit Order All Cache Gap After Visit Call Ready En Run). }
exact(Move (state_frame x) (set_locals ls(dec_clock x))eq_refl
(proj1(sstore_before_original h x I site args (proj1 M)(Move h (state_frame h)eq_refl Init) Whole Lex Here))).
Qed.
End Qz3127.

Module Qz3128.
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
Import Qz1c13 Qz1f38 Qz227b Qz22ec Qz212c Qz212d Qz1c11 Qz1f3a Qz105f Qzd4 Qz3 Qz1 Qz1a9 Qzde Qzd52 Qzf21 Qz18 Qzdf7 Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz249e Qz22f1 Qz24ad Qz249f Qz2498 Qz3127 Qz24a7 Qz249a Qz247b Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem current_from_tracked input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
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
w2n(block_key_address bs)+64<=w2n log ->
separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) ->
lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
body=read_storage_body /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
remaining_links (set_locals ls(dec_clock x)) tx /\
readable_block (set_locals ls(dec_clock x)) bs target.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Gap Sep Init Lex Call En.
pose proof(rows_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Sep)as Clear.
destruct(current_cache_from_original input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW
ltac:(intros u p ol ort v z Visit Enter Read;exact(Clear u original_phrase read_args ol Visit ltac:(split;reflexivity))) Lex Call En)
as(-> & Addr & Post & _).
split;[reflexivity|split;[exact Addr|split;[exact Post|]]].
destruct(sstore_current_site h x site args Lex Call)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
destruct(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target original_phrase read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> & Pc & C & K & Arg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Visit)Called Enter)as Hit.
assert(E:state_frame(set_locals ls(dec_clock x))=state_frame z)by(rewrite Resume;reflexivity).
apply(readable_block_frame z _ bs target E).
apply(setter_readable z bs pl rows n bo arr tx log builder msg fence first kb h target Gd).
exact(setter_original input ctxt s0 k lower sys (set_locals ol(dec_clock u)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache value
D Sys (Qze3.reached_trans _ _ _ _ _ _ At Hit) U P Work WS B L C Pc Loc Order K Arg
(tracked_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (h,target,Gd)
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Init u original_phrase read_args ol Visit Called)
(Clear u original_phrase read_args ol Visit Called) Read Cut).
Qed.
End Qz3128.

Module Qz3129.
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
Import Qzd65 Qz2113 Qz22f8 Qz22f9 Qz2121 Qz2120 Qz211c Qz1 Qz156e Qz1669 Qz184e Qzd52 Qz1521 Qz18 Qzed2 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz146c Qz159.
Import Qz4f Qz153c Qz1828 Qzebc.
Import ListNotations.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

(* Both possible journal targets are above the journal. This also
   protects unregistered words of the witness forest below the cache. *)
Theorem selected_before_log {F}(s t:state 64 F)tx floor log kb address lo items hp outer registry count target ret:
mapped s ->selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n log ->contained_word b len x ->
memory t x=memory s x.
Proof.
intros M (Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)
Low Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & Floor & Each & _) & _).
pose proof(ready_segments_below s hp outer (table_address outer) 88 (proj1 Ro) (or_introl(conj eq_refl eq_refl)))as Top.
set(owns:=fun (d:word 64)n=>(d=log /\n=journal_bytes) \/ (88<=w2n d /\24<=n /\w2n d+n<=w2n log)).
assert(JSize:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bounds:forall d n,owns d n ->88<=w2n d /\24<=n /\w2n d+n<=w2n hp).
{ intros d n [[-> ->]|(Min & Sz & End)];lia. }
assert(Log:owns log journal_bytes)by(left;auto).
assert(Group:forall r,truncate_row s hp r ->w2n log+journal_bytes<=w2n(table_address r) ->
reusable_instance_group s hp owns [r]).
{ intros r Tr Bound;split;[|intros q u [<-|[]][<-|[]];congruence].
intros q [<-|[]];split;[exact(proj1 Tr)|].
intros d n c k [[-> ->]|(Min & Sz & End)] Seg.
- exact(earlier_region_apart s hp r log journal_bytes Tr Bound _ _ c k (conj eq_refl eq_refl) Seg).
- exact(earlier_region_apart s hp r d n Tr ltac:(lia) _ _ c k (conj eq_refl eq_refl) Seg). }
destruct Choice as[Miss|(r & I & W & Pair)].
- assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns []
M H Base Al Fit J Cap Ro Q Table Addr (Group outer Ro Floor) ltac:(intros q []) Bounds Log K Miss Run)
as(stop & row & src & Pt & Aligned & Grow & Eq & _ & New & _ & _ & Gt & Unique & Keep & _).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x (or_intror(conj Min(conj Size End))) (or_introl End) Cell).
- destruct(Each r I)as(Tr & Earlier & Above & _).
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns [] M H Fit J Cap Tr Q Pair K
(Group r Tr Above) ltac:(intros q []) Bounds Log Run)
as(stop & row & Pt & Aligned & Grow & Eq & _ & _ & Gt & Keep & _).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x (or_intror(conj Min(conj Size End))) (or_introl End) Cell).
Qed.
End Qz3129.

Module Qz312a.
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
Import Qzd65 Qz2113 Qz22f8 Qz22f9 Qz2121 Qz2120 Qz211c Qzd4 Qz1 Qz156e Qz1669 Qz184e Qz4a Qzd52 Qz1521 Qz18 Qzed2 Qz30ca Qz3129 Qz30c9 Qz1342 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz146c Qz159.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Theorem selected_account_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->w2n bs+80<=w2n log ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros RX Away M Rows State Addr K Table Query Run Min Before.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _).
pose proof State as(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice).
pose proof Lay as(_ & _ & _ & BT & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Group0 & ND & _).
destruct(selected_before_log s t tx floor log kb address lo items hp outer registry count target ret
M State ltac:(lia) Addr K Table Query Run)as(endhp & _ & _ & _ & Slab).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(sparse_account_snapshot s t bs tx top old Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply(Slab bs 80);try lia.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt log);lia);lia.
- intros peer InOld.
assert(InA:List.In peer((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;now left).
split;[exact(proj1(proj1 Group0 peer InA))|].
intros b0 size a Seg Cell.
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
+ destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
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
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peers).
refine(Peers peer b0 size a _ Seg Cell).
apply List.in_or_app;right;apply remove_spec;split;[exact InA|].
destruct(tx_outer_row s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(txRow & InTx & CellTx & _).
rewrite (proj2 Slot) in CellTx;injection CellTx as Eq.
rewrite Eq;unfold active in ND;rewrite <-List.app_assoc in ND.
exact(distinct_parts old (fresh++warm) peer txRow ND InOld (List.in_or_app _ _ _(or_introl InTx))).
+ destruct(Each r I)as(Tr & Earlier & _).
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
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & Peers).
exact(Peers peer b0 size a (List.in_or_app _ _ _(or_intror InA)) Seg Cell).
Qed.
End Qz312a.

Module Qz312b.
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
Import Qzd65 Qz2113 Qz22f8 Qz22f9 Qz2121 Qz2120 Qz211c Qz1 Qz156e Qz1669 Qz184e Qzd52 Qz1521 Qz18 Qzed2 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz146c Qz159.
Import panProps.
Import Qz1ef9 Qz1c09 Qz1f38 Qz20d6 Qz2151 Qz17c Qzd4 Qz22fa Qz3129 Qz4f.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Theorem selected_receipt_cache {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X ws item:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
88<=w2n log ->w2n bs<=w2n log ->
live_cache s ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
live_cache t ws item /\cache_placed t ws bs.
Proof.
intros RX Away M Rows State Addr K Table Query Run Low Before Live Place Gap High.
destruct(selected_before_log s t tx floor log kb address lo items hp outer registry count target ret
M State Low Addr K Table Query Run)as(stop & Pt & Al & Grow & Earlier).
pose proof(selected_packet_words s t bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X
RX Away M Rows State Addr K Table Query Run)as Keep.
destruct(cache_slot_below_block s ws bs item Live Place)as(Min & End).
destruct Live as(h & H & _ & _ & Base & R).
pose proof State as(_ & _ & _ & (_ & _ & _ & _ & Hp & _) & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exists stop;refine(conj Pt(conj Al(conj(proj2 Grow)(conj Base _)))).
refine(cache_regions_frame s t hp stop ws item R (proj1 Grow) _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (storage_selection_and_write,s) (proj1 M) eq_refl _ _ Run).
+ intros b len x Part Cell.
destruct(cache_regions_fit s hp ws item Base R b len Part)as(Lb & Size & _).
destruct(N.lt_ge_cases (w2n log)(w2n b+len))as[Large|Small].
* destruct Part as[(-> & ->)|Seg];[lia|].
refine(Keep b len x (High b len Seg Large) _ Cell).
destruct(Gap b len Seg);[right|left];assumption.
* exact(Earlier b len x Lb Size Small Cell).
- destruct Place as(l & u & Lo & P).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
pose proof P as(tab & b & i & v & c & S & Bound & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Lo|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros x Lx Ux.
apply(Earlier ws (w2n bs-w2n ws) x Min ltac:(lia) ltac:(lia));unfold contained_word;lia.
Qed.
End Qz312b.

Module Qz312c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qze97 Qz2607 Qz22f8 Qz2609 Qz260a Qz211c Qz1 Qz184e Qz1466 Qzd52 Qz18 Qzf0d Qzc08 Qz146c.
Open Scope N_scope.


Theorem receipt_selected_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_tables_owning t bs tx msg fence first X /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros RX Sep M State Before L After Older Buf Hp Addr K Table Query Run RM Rows.
destruct(mixed_selected_reservations s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & RT & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
RX State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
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
End Qz312c.

Module Qz312d.
Import Qz2151 Qz312a Qz30c9.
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
Import Qz1c09 Qz229a Qz229b Qz1f38 Qz22f8 Qz20f7 Qz182f Qz215b Qz1c32 Qzd4 Qz1 Qz184e Qzd52 Qz18 Qz55 Qzed2 Qz312b Qz312c Qz22fb Qze97 Qzf0d Qz670 Qzc08 Qz146d Qz146c Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

(* The new table is allocated at or above the heap pointer at lookup.
   History replay may need a higher floor than the transaction base. *)
Theorem receipt_lookup_rows_at {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item (lo:N):
(forall h,heap_ptr_at s h ->lo<=w2n h) ->mapped s ->floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning s bs tx msg fence first X ->
(forall q,List.In q items ->apart_from X q) ->
w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
live_cache s ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
Qz30c9.account_snapshot s t bs tx /\live_cache t ws item /\cache_placed t ws bs /\
runtime_tables_owning t bs tx msg fence first X /\
exists next,floored_rows t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros Lower M R0 B A Addr Key Table Pos Run RX Away Ord Buf RM Live0 Place Gap High.
pose proof(storage_buffer_rows s bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia) R0)as R.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
pose proof(preserve_reservations_frame s en bs tx msg fence first Entry X RX)as RE.
assert(RF:runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame t fin bs tx msg fence first (eq_sym Exit) _ RM). }
assert(HighLog:lo<=w2n hp).
{ pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & H & _) & _).
apply Lower;unfold heap_ptr_at;rewrite <-(f_equal (@globals 64 _) Entry:globals en=globals s);exact H. }
assert(Query:eval en storage_selection_guard=Some(ValWord(n2w 1)) ->
w2n target<=w2n log \/mixed_query en hp outer target).
{ intro Miss.
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(created_outer_query en bs tx msg fence first hp outer target
(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created) (proj2 Slot) H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(preserve_reservations_frame s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell en tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique en hp top outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
}
split.
{ destruct(cache_slot_below_block s ws bs item Live0 Place)as(Low & Fit).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
exact(selected_account_snapshot en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
RE Away Me Re Selected Ad K T Query Update ltac:(lia) B). }
destruct(selected_receipt_cache en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X ws item
RE Away Me Re Selected Ad K T Query Update ltac:(lia) ltac:(lia)
(live_cache_same s en ws item Live0 (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))
(cache_placed_eq s en ws bs Entry Place) Gap High)as(Curr & Placed).
split;[exact(live_cache_same fin t ws item Curr (f_equal(@memory_globals _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(cache_placed_eq fin t ws bs Exit Placed)|].
destruct(receipt_selected_rows en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X
RE Away Me Selected B ltac:(lia) A Ord Buf HighLog Ad K T Query Update RF Re)as(Own & next & Rows & Sep).
split;[exact(preserve_reservations_frame fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Sep].
refine(rows_frame_step fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B A Exit _).
apply(storage_buffer_rows fin bs pl rows n bo arr tx prior log kb (n2w 0)address builder msg fence first lo next);[|exact Rows].
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qz312d.

Module Qz312e.
Import Qz30da Qz30c9.
Import Qzc54 Qz159.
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
Import Qz1c09 Qz229a Qz1f38 Qz22f7 Qz2126 Qz20f7 Qz1862 Qz218c Qz182f Qz2402 Qz1c32 Qz210a Qz8b7 Qz3 Qz1 Qz1388 Qz44f Qz184e Qz1f4a Qz1a9 Qz23 Qzd52 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qz55 Qz30cf Qz312d Qz3068 Qz1981 Qz203d Qze3 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz6a5 Qz22e7 Qz4f.
Import Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem set_storage_rows_at input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item (lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall h,heap_ptr_at s h ->lo<=w2n h) ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
Qz30c9.account_snapshot s t bs tx /\live_cache t ws item /\cache_placed t ws bs /\
runtime_tables_owning t bs tx msg fence first X /\
exists next,floored_rows t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros D start Sys FromSys Work U P Lower Rows RT Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply Links;rewrite <-Id;exact Slot. }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items).
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Entry Rows)as Rc.
destruct(placed_frame_eq s account ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(Place & Prefix).
assert(Mode:account_key_phase true account tx target /\account_block_key account bs target \/
table_resident_key_at account tx 8 20 target /\table_resident_key_at account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)
(read_indexes_state_frame s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block)). }
destruct(dispatch_optional_cache input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys (Qze3.reached_trans _ _ _ _ _ _ FromSys At) U P Read ltac:(lia) Work Sponge target Mode Arg Prefix Place)as(Placed & New).
pose proof(proj2(read_optional_snapshot input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge Ta target Mode Arg))as Sacc.
assert(Both:R after /\packet_reservations account after bs tx msg fence first (fun _ _=>True) /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
pose proof(resident_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Kp Kb Arg Ta)as Pass.
split.
{ exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target Kp Kb Arg Rc). }
split;[exact Pass|left].
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split.
{ exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Rc). }
split;[|right;exact Pos].
exact(optional_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Ta). }
destruct Both as(Ra & Pass & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Frame Ra)as Re.
assert(EnFloor:forall h,heap_ptr_at en h ->lo<=w2n h).
{ intros h Ptr.
destruct Ta as(hp & _ & _ & _ & H & _ & Lim & _).
assert(Bound:lo<=w2n hp).
{ apply Lower;unfold heap_ptr_at;rewrite <-(f_equal (@globals 64 _) Entry:globals account=globals s);exact H. }
destruct(returning_marked_heap_floor (function_body guestFn_get_account_optional) account after lo v (proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ hp(conj H(conj Bound Lim))) Read)as(top & Pt & Enough & _).
unfold heap_ptr_at in Ptr;rewrite (f_equal (@globals 64 _) Frame:globals en=globals after) in Ptr.
rewrite Ptr in Pt;now injection Pt as <-. }
destruct(receipt_lookup_rows_at en fin bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item
lo EnFloor Me Re B L Ad K Ox Pos Tail (preserve_reservations_frame after en _ _ _ _ _ Frame X RaX)
Away Ord Buf (preserve_reservations_frame t fin _ _ _ _ _ (eq_sym Exit) _ RM)
(live_cache_same after en ws item (proj1 New) (f_equal(@memory_globals _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))
(cache_placed_eq after en ws bs Frame Placed) Disjoint Track)as(Slookup & Live & Pl & Own & next & Result & Gap).
split.
{ refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s account fin bs tx
(account_snapshot_frame s s account bs tx Entry(account_snapshot_start s bs tx)) _).
exact(account_snapshot_trans account en fin bs tx (account_snapshot_frame account after en bs tx Frame Sacc) Slookup). }
split;[exact(live_cache_same fin t ws item Live (f_equal(@memory_globals _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(cache_placed_eq fin t ws bs Exit Pl)|].
split;[exact(preserve_reservations_frame fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Gap].
exact(rows_frame_step fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B L Exit Result).
Qed.

Theorem set_storage_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
live_cache t ws item /\cache_placed t ws bs /\
runtime_tables_owning t bs tx msg fence first X /\
exists next,floored_rows t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros D start Sys FromSys Work U P Rows RT.
intros Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
refine(proj2(set_storage_rows_at input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item
(w2n tx) D Sys FromSys Work U P _ Rows RT Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track)).
intros h H.
destruct RT as(top & _ & _ & _ & Pt & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,Pt;rewrite Pt in H;injection H as <-;lia.
Qed.
End Qz312e.

Module Qz312f.
Import Qz30c9 Qz30cb Qzd65.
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
Import Qz1f0a Qz1c09 Qz229a Qz182f Qz26ec Qz8b7 Qz3 Qz1 Qz44f Qz1a9 Qzd52 Qz185f Qz185e Qz5d5 Qz81 Qz11c8 Qz129a Qz312e Qz308e Qze97 Qzf0d Qz1e Qz22e7 Qz4f.
Import Qzd4 Qz247b.
Import Qz30b7 Qz3120.
Import Qz5 Qz1f41 Qz1efa Qz1684 Qz184e Qz1466 Qzc08 Qzed2 Qz156b.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz159.
Local Opaque guestAst.

(* Take rows from the separated bundle and the lower bound from the
   history. Extra registered addresses in either proof may be dropped. *)
Lemma history_bundle_subset {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first (w2n tx) L ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists keep,floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo keep /\
forall q,List.In q keep ->List.In q L.
Proof.
intros (prior & (rn & A) & _) (other & Live & Floor).
destruct(intersect_storage s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L A)) Live)as(small & Meet & Spec).
destruct Meet as(m & all & Key & Cap & Dir & Hist & RM & OH & _).
destruct A as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct(registered_sublist small L)as(keep & I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj2(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+ intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
* intros q Hit;exact(Each q(Sub q Hit)).
* intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
* intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+ intros p Reg;destruct(Cv _ (proj1(proj1(Spec p)Reg)))as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;exact(proj1(proj1(I q)Hit)).
Qed.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem history_set_storage_bundle input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws address (lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall h,heap_ptr_at s h ->lo<=w2n h) ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
floored_live t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo /\Qz30c9.account_snapshot s t bs tx.
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM Lower
(RT & item & addr & inner & Cache & Gaps & Disjoint & High & Rows & Away) Prior.
assert(addr=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/cache_regions ws item b len).
assert(RX:runtime_tables_owning s bs tx msg fence first Full).
{ refine(runtime_subset s bs tx msg fence first Full _ (join_reservations s bs tx msg fence first _ _ RT
(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)) _).
intros b len [Pkt|Part];[now left|right;now right]. }

destruct(history_bundle_subset s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
destruct(set_storage_rows_at input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address keep target kb ret Full sys ws item lo
D Sys FromSys Work U P Lower Start RX (fun q Hit=>Away q(Sub q Hit)) Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Snap & _ & _ & _ & next & (reg & (count & Result) & Floor) & _).
split;[|exact Snap];exists reg;split;[exists count,next;exact Result|exact Floor].
Qed.
End Qz312f.

Module Qz3130.
Import Qz30c9 Qz30cb Qzd65.
Import Qz312f Qz1684.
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
Import Qz218c Qz22ec Qz182f Qz1c11 Qz1f3a Qz2151 Qz8b7 Qz3 Qz1 Qz184e Qz1a9 Qzd52 Qzdf7 Qz5d5 Qz81 Qz11c8 Qz30b7 Qz22f1 Qz3111 Qz306c Qz3110 Qz308e Qz30b5 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz6ac Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem store_read_motion_floor body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,
floored_live c bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
floored_live t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo /\Qz30c9.account_snapshot c t bs tx) /\
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
set(builder:=BuilderKeyBuffer buf).
enough(Read: (forall lo item address inner,
placed_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->
floored_rows c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
Qz30c9.account_snapshot c t bs tx /\preserves_reservations c t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner /\
exists post,placed_prefix t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg post /\forall hp,heap_ptr_at c hp ->cache_separation_step hp item post)).
{ split.
{ intros address lo Prior.
destruct Init as(_ & item & active & inner & Cache & Gaps & Loc & High & Rows & Sep).
assert(active=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst active.
destruct(history_bundle_subset c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
assert(Clear:forall r,List.In r keep ->apart_from(instance_segments item)r).
{ intros q I b len u size Seg;exact(Sep q (Sub q I) b len u size (or_intror(or_intror Seg))). }
destruct(Read lo item address keep Cache Gaps Start Loc Clear)as(Snap & _ & (reg & (count & Result) & Floor) & _).
split;[|exact Snap];exists reg;split;[exists count,keep;exact Result|exact Floor]. }
pose proof(fun i a l p g r j o=>proj2(Read (w2n tx) i a l p g r j o))as Only;clear Read;rename Only into Read.
split.
- exact(store_bundle_read c t bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) L Init Read).
- destruct Init as(_ & item & address & inner & Cache & Gaps & Loc & High & Rows & Sep).
assert(Clear:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros q I b len u size Seg;exact(Sep q I b len u size (or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(_ & _ & it & Pc & _ & Grow).
exact(cache_motion_witness c t ws item it (proj1(proj2 Cache))(proj1(proj2 Pc))Grow). }
- intros lo item address inner (Place & Prefix) Loc Rows Log Sep.
pose proof(cache_slot_below_block c ws bs item (proj1 Prefix) Place)as(_ & Bound).
destruct Choice as[->|(-> & Gap & Links & Sk)].
+ exact(storage_read_rows (function_body guestFn_get_storage_original) input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D (or_introl eq_refl) Sys At U P Work ltac:(lia) B L Prefix Place Loc Order Key Addr K88 ltac:(lia) Rows Log Sep Run Cut).
+ exact(storage_get_rows input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D Sys At U P Work ltac:(lia) B L Prefix Place Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut).
Qed.

Theorem store_read_motion_bundle body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
exact(proj2(store_read_motion_floor body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)).
Qed.
End Qz3130.

Module Qz3131.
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
Import Qz1ef9 Qz1f0c Qz20f7 Qz1f0e Qz1c32 Qz8b7 Qz3 Qz17c Qz1 Qz1a9 Qzde Qzd52 Qz473 Qz2307 Qz18 Qz2c Qz10 Qze93 Qz81 Qz54 Qz55 Qz308e Qz1576 Qz165f Qz1828 Qz5 Qz1c5c Qzc.
Import Qz30b7 Qz1c13 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem store_bundle_return (s t:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion s x in
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame y) ->
I y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=dispatch_entry s(n2w 85)).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,state_frame z=state_frame y /\I y /\startup_stack y ev rec).
{ assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(handler_exception_gen frame_dispatch_call s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl (fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep) & Motion) & Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y /\be x=be y /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,dispatch_return_frame u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write (Dom & Byte & Keys & Words).
assert(Data:memaddrs v=memaddrs u /\be v=be u /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_ & D & B & K & _)];[|exact(conj D(conj B K))].
split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]].
intros;now rewrite(f_equal (@globals 64 _) E:globals v=globals u). }
destruct Data as(D & B & K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(rows_dispatch_call bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(rows_frame_step y z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After SF Rows)|];
split;[refine(Keep y z (or_introl SF) _ _);[intros;now rewrite(f_equal (@memory 64 _) SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|
exact(startup_stack_data y z ev rec (f_equal (@memory_globals _) SF) Stack)]) Call)
as(Next & (Dm & Byte & Keys & Words) & _).
assert(PC:cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first y t _ _ Dm Byte Words Prefix).
+ intros name A;apply Keys;apply in_or_app;now left.
+ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 M) eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)).
}
split;[|exact(motion_same_tail s y t ws item (proj1 Prefix)(proj1 PC)Motion)].
split;[exact(runtime_tables_heap_frame y t bs tx msg fence first X RT Dm Byte Keys Words)|].
exists item,address,inner;refine(conj (conj _ PC)(conj Loc(conj High(conj Clear(conj Next Sep))))).
- apply(cache_placed_slab y t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
Qed.
End Qz3131.

Module Qz3132.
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
Import alignment.
Import Qz3 Qz318 Qze0 Qz11fd Qz31e Qz11fb Qz1010 Qz215c.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Definition no_setter:=excludes_site (fun _=>false)(fun f=>negb(bool_decide(f=strlit "set_storage"))).
Lemma setter_not_absent {F} p(s:state 64 F) q u args:
lreach p s q u ->calls_here q(strlit "set_storage")args ->no_setter p=true ->False.
Proof.
intros Lex Here Absent.
assert(B:no_setter q=true).
{ clear Here;induction Lex as[|a b c d L IH Step];[exact Absent|].
destruct Step;unfold no_setter in *;cbn[excludes_site]in IH;
try apply andb_true_iff in IH as[_ IH];try apply andb_true_iff in IH as[U V];
try exact IH;try assumption;destruct(negb _);assumption. }
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
unfold no_setter in B;cbn[excludes_site]in B;repeat match type of B with context[match ?o with _=>_ end]=>destruct o end;discriminate B.
Qed.

Fixpoint setter_tail(p:prog 64):option(prog 64):=
if storage_call_mark p then Some p else match p with
|Dec _ _ _ b=>setter_tail b
|DecCall _ _ f _ b=>if bool_decide(f=strlit "set_storage")then None else setter_tail b
|Seq a b=>if no_setter a then setter_tail b else None
|_=>None end.

Lemma setter_suffix {F} p:forall(s x:state 64 F) q args,setter_tail p=Some storage_call_tail ->
lreach p s q x ->calls_here q(strlit "set_storage")args ->
caller_path storage_call_mark storage_call_tail x p s /\
q=panLang.Call(Some(None,None))(strlit "set_storage")storage_actual_args.
Proof.
assert(Base:forall a(s x:state 64 F)q args,a=storage_call_tail ->
lreach a s q x ->calls_here q(strlit "set_storage")args ->
caller_path storage_call_mark storage_call_tail x a s /\
q=panLang.Call(Some(None,None))(strlit "set_storage")storage_actual_args).
{ intros a s x q args -> Lex Here.
destruct(lreach_seq_inv _ _ _ _ _ Lex)as[[-> _]|[L|(u & _ & L)]];[contradiction| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Bad & _)];[split;[constructor|];reflexivity|discriminate Bad].
- exfalso;exact(setter_not_absent _ _ _ _ _ L Here eq_refl). }
induction p;intros st sx prog0 actual Check Lex Here;cbn[setter_tail]in Check;
try discriminate Check.
all: try (destruct(storage_call_mark _)eqn:Mark in Check;
[apply (f_equal (fun o=>match o with Some v=>v|None=>storage_call_tail end)) in Check;cbn in Check;rename Check into E;exact(Base _ _ _ _ _ E Lex Here)|]).
all: try discriminate Check.
- destruct(lreach_dec_inv _ _ _ _ _ _ _ Lex)as[[-> _]|(v & E & Sh & L)];[contradiction|].
destruct(IHp _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_dec; eassumption || reflexivity|exact Eq].
- destruct(no_setter p1)eqn:No in Check;[|discriminate Check].
destruct(lreach_seq_inv _ _ _ _ _ Lex)as[[-> _]|[L|(u & A & L)]];[contradiction|exfalso;exact(setter_not_absent _ _ _ _ _ L Here No)|].
destruct(IHp2 _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_seq; eassumption|exact Eq].
- destruct(bool_decide _)eqn:No in Check;[discriminate Check|].
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lex)as[[-> _]|(b & ls & rt & v & u & E & Run & Sh & Rt & L)].
+ destruct Here as[Eq _];rewrite Eq in No;discriminate No.
+ destruct(IHp _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_bind; eassumption || reflexivity|exact Eq].
Qed.

Lemma sstore_tail_check:setter_tail(function_body guestFn_op_sstore)=Some storage_call_tail.
Proof. vm_compute;reflexivity. Qed.
End Qz3132.

Module Qz3133.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qz17c.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz23.
Local Opaque guestAst guest_table.
Import Qz1532 Qz1522 Qz1524 Qz11ab Qzebc Qze97.
End Qz3133.

Module Qz3134.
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
Import alignment.
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz77f.
Import Qz138d.
Import Qz138e Qz4.
Import Qz1 Qze1 Qz138f Qz138c Qz679 Qze3 Qz54.
Import Qzd4 Qz215c Qz184 Qz67.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
End Qz3134.

Module Qz3135.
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
Import alignment.
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz77f.
Import Qz138d.
Import Qz138e Qz4.
Import Qz1 Qze1 Qz138f Qz138c Qz679 Qze3 Qz54.
Import Qzd4 Qz215c Qz184 Qz67.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Import Qz3134 Qz4d Qzd7f Qz906 Qzeb.
Local Opaque guestAst.




Definition sstore_epilogue:=Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))):prog 64.
End Qz3135.

Module Qz3136.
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
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Import Qz1557 Qz3133 Qzdd9 Qzcdb Qz8d7 Qz906 Qz1099 Qz10d5 Qz6ad Qz8b8 Qz8c4 Qz8c3 Qz679 Qzfe0 Qzdda Qzd4d Qz8e9.
Import SourceSemantics.
Import Qzccc Qz1c3 Qz5d5 Qz44f Qz23 Qz7 Qz453.
Local Opaque guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qzf0d Qz450.
Import Qz3135 Qz8c Qz50 Qz51 Qz5c Qzeb.
Lemma sstore_epilogue_words {F}(s t:state 64 F)frame ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord frame) ->
evaluate(sstore_epilogue,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,a<>frame ->memory t a=memory s a.
Proof.
intros C Ev Run;destruct(literal_call_then_return _ _ _ _ _ _ s t ret C(proj2 jumpdest_lookups)Run)as(rv & u & Pc & Finish).
pose proof(direct_return_frame _ _ _ _ Finish)as Frame.
lazymatch type of Pc with evaluate(_,?x)=_=>set(en:=x)in * end.
change(FLOOKUP(globals en)(strlit "ev")=Some(ValWord frame))in Ev.
unfold function_body in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(return_after_store _ _ _ _ _ _ Pc)as(v & Write & Return).
destruct(stored_value _ _ _ _ Write)as(value & V);destruct(addition_inputs _ _ _ _ V)as(x & y & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _(gas_address_eval en _ frame 0 Ev)V Write)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(_ & G).
pose proof(direct_return_frame _ _ _ _ Return)as Exit.
assert(E:state_frame t=state_frame v)by exact(eq_trans Frame Exit).
split;[change(globals(state_frame t)=globals en);rewrite E;exact G|].
intros a Ne;change(memory(state_frame t)a=memory en a);rewrite E;apply Keep;rewrite(proj1 WORD_ADD_0);congruence.
Qed.
End Qz3136.

Module Qz3137.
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
Import Qzd7f Qz3 Qz51 Qz8c Qz8b1 Qz473 Qzeb Qze89 Qze1 Qz31e Qz81 Qzf19 Qz54 Qz3132 Qz906 Qze99 Qze97 Qz5 Qz1010 Qz3136 Qz215c Qz3135 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma setter_epilogue {F}(h x z y:state 64 F)site args body ls rt v r:
code h=guest_table ->evaluate(opcode,h)=(r,y) ->finish_or_error r ->
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Qz81.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
exists ret u fin,r=Some(panSem.Return ret) /\state_frame u=state_frame z /\
code u=guest_table /\evaluate(sstore_epilogue,u)=(Some(panSem.Return ret),fin) /\
state_frame y=state_frame fin.
Proof.
intros C Run Good Lex Here En Writer.
destruct(setter_suffix _ _ _ _ _ sstore_tail_check Lex Here)as(Path & Eq).
subst site;destruct Here as(_ & <-).
pose proof(path_code _ _ C _ _ (lreach_reached _ _ _ _ Lex))as Cx.
destruct(evaluate(storage_call_tail,x))as[out fin]eqn:Tail.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(last & Eval & Exit).
rewrite Run in Eval;injection Eval as <- <-.
unfold storage_call_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite fix_clock_evaluate in Tail.
destruct En as(vs & Args & Look & Tick).
match type of Tail with context[evaluate(?call,x)]=>rewrite(evaluate_eqn call)in Tail end.
cbn[evaluate_body]in Tail;rewrite Args,Look in Tail.
destruct(clock x=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Writer in Tail.
destruct(negb _)in Tail;[injection Tail as Bad _;subst r;contradiction|].
set(u:=set_locals(locals x)z).
change(evaluate(sstore_epilogue,u)=(r,fin))in Tail.
assert(Cu:code u=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Writer)Cx)).
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- exists ret,u,fin;exact(conj eq_refl(conj eq_refl(conj Cu(conj Tail Exit)))).
- change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(evm_free_sound(sstore_epilogue,u)Cu ltac:(vm_compute;reflexivity) _ _ Tail exn eq_refl).
Qed.

Lemma setter_tables_back {F}(z u fin t:state 64 F)ret ev bs pl rows n bo arr tx log builder msg fence first:
state_frame u=state_frame z ->code u=guest_table ->
evaluate(sstore_epilogue,u)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->
active_child fin ev ->scratchStart<=w2n ev ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros U C Run T Act Low Tables.
assert(G:globals fin=globals u).
{ destruct(literal_call_then_return _ _ _ _ _ _ u fin ret C(proj2 jumpdest_lookups)Run)as(rv & endpc & Pc & Finish).
unfold function_body in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(return_after_store _ _ _ _ _ _ Pc)as(v & Write & Return).
pose proof(eq_trans(direct_return_frame _ _ _ _ Finish)(direct_return_frame _ _ _ _ Return))as Eq.
change(globals(state_frame fin)=globals u);rewrite Eq;exact(proj2(store_keeps_bindings _ _ _ _ Write)). }
unfold active_child in Act;rewrite G in Act.
destruct(sstore_epilogue_words u fin ev ret C Act Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(runtime_msg_state_frame u z bs pl rows n bo arr tx log builder msg fence first (eq_sym U) _).
pose proof(runtime_msg_state_frame t fin bs pl rows n bo arr tx log builder msg fence first (eq_sym T) Tables)as Post.
pose proof Post as(hp & old & fresh & warm & Ptr & A & Bound & _).
refine(runtime_message_frame fin u bs pl rows n bo arr tx log builder msg fence first hp hp
Post Ptr _ A (conj(N.le_refl _)Bound) _ _ (eq_sym D)(eq_sym B) _).
- unfold heap_ptr_at;rewrite <-G;exact Ptr.
- now rewrite G.
- now rewrite G.
- intros a H;symmetry;apply Words;change(w2n hp<=scratchStart)in Bound;intro E;subst a;lia.
Qed.
End Qz3137.

Module Qz3138.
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
Import Qz1f0a Qz1c09 Qz229a Qz182f Qz26ec Qz8b7 Qz3 Qz1 Qz44f Qz1a9 Qzd52 Qz185f Qz185e Qz5d5 Qz81 Qz11c8 Qz129a Qz312e Qz308e Qze97 Qzf0d Qz5 Qz1e Qz22e7 Qz4f.
Import Qzd4 Qz247b.
Import Qz30b7 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem set_storage_bundle input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin s ->cache_motion origin t).
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM
(RT & item & address & inner & Cache & Gaps & Disjoint & High & Rows & Away).
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/cache_regions ws item b len).
assert(RX:runtime_tables_owning s bs tx msg fence first Full).
{ refine(runtime_subset s bs tx msg fence first Full _ (join_reservations s bs tx msg fence first _ _ RT
(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)) _).
intros b len [Pkt|Part];[now left|right;now right]. }
destruct(set_storage_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address inner target kb ret Full sys ws item
D Sys FromSys Work U P Rows RX Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Live & Placed & Own & next & Result & Gap).
split;[|intro origin;exact(motion_same_tail origin s t ws item (proj1 Prefix) Live)].
split;[exact(runtime_subset t bs tx msg fence first X Full Own (fun b len Pkt=>or_introl Pkt))|].
exists item,address,next;refine(conj(conj Placed _)(conj Gaps(conj Disjoint(conj High(conj Result Gap))))).
destruct Prefix as(_ & Sep & KeyGap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first Live Sep KeyGap _).
refine(runtime_subset t bs tx msg fence first _ _ (join_reservations t bs tx msg fence first _ Full RM Own) _).
intros b len [Part|Part];[now left|right;now right].
Qed.

Lemma guarded_outer_floor {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:
guarded_input s bs pl rows n bo arr tx log builder msg fence first kb (fun addr _=>w2n tx+72<=w2n addr) ->
forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p.
Proof.
intros (_ & prior & addr & lo & inner & Floor & reg & (rn & _ & _ & Dir & _) & _) p At.
destruct Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
rewrite At in Slot;injection Slot as Eq;now rewrite Eq,Id.
Qed.
End Qz3138.

Module Qz3139.
Import Qz30c9 Qz30cb Qzd65.
Import Qz312f Qz159 Qz1684.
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
Import Qz1c5b Qz2258 Qz229a Qz227b Qz182f Qz228a Qz105f Qz8b7 Qzd4 Qz3 Qz44f Qz1a9 Qzde Qz1ebf Qzd52 Qz12bc Qz18 Qz185f Qz185e Qz5d5 Qz31e Qz81 Qz11c8 Qz129a Qz249a Qz247b Qz308e Qz30b5 Qz3138 Qze3 Qze97 Qz5 Qz1010 Qz1e Qz4f.
Import Qz30b7 Qz3120.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem store_write_site_with_floor input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz81.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,(forall hp,heap_ptr_at x hp ->lo<=w2n hp) ->
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
floored_live z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\Qz30c9.account_snapshot x z bs tx) /\
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin x ->cache_motion origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L (Input & Mode0) Run Time RM Bundle.
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(store_operand x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Bundle)as Init.
pose proof Init as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _) & _).
pose proof(read_indexes_state_frame x s bs tx eq_refl (proj1 Input))as Ix.
pose proof(proj2(setter_mode_keep x s bs tx msg fence first (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(preserve_reservations_frame x s bs tx msg fence first eq_refl) Mode0))as Query.
change(separated_block_account_key bs target \/created_key s bs tx msg fence first target)in Query.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qz12bc.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
{ intros address lo Lower Live.
destruct(history_set_storage_bundle input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws address lo
D Sys (reached_trans _ _ _ _ _ _ Path Visit) Work U Pair
(guarded_outer_floor x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Lower Init
(floored_live_frame x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live))as(Next & Snap).
exact(conj Next(account_snapshot_trans x s z bs tx
(account_snapshot_frame x x s bs tx eq_refl(account_snapshot_start x bs tx)) Snap)). }
exact(set_storage_bundle input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws
D Sys (reached_trans _ _ _ _ _ _ Path Visit) Work U Pair
(guarded_outer_floor x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Init).
Qed.

Theorem store_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz81.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin x ->cache_motion origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle.
exact(proj2(store_write_site_with_floor input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle)).
Qed.
End Qz3139.

Module Qz313a.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qz1c09 Qz3ae Qz3 Qz318 Qz319 Qz2db Qz3ad Qz5be Qz7c1 Qz31e Qz81 Qz30b7 Qz3ab Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_read_mark (p:prog 64):bool:=
match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_storage" \/ f=strlit "get_storage_original")
|_=>false end.

Local Example store_floor_checks:
forallb(excluded_entry store_read_mark writer_family)(functions guestAst)=true /\
check_marks [] opcode=true /\writes_other_heap opcode=true /\
excludes_site mem_init_mark after_memory_init opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem store_read_floor {F}(s x:state 64 F) low site f args:
code s=guest_table ->allocated_through low(globals s) ->reached opcode s site x ->
calls_here site f args ->(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
allocated_through low(globals x).
Proof.
intros Code Init At Here Name.
destruct store_floor_checks as(Table & Marks & Pure & NoInit).
assert(NoReset:forall p z a,reached opcode s p z ->calls_here p(strlit "mem_init")a ->False).
{ intros p z a Visit Hit;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[calls_here]in Hit;try contradiction;destruct Hit as[-> _];discriminate Off. }
refine(runtime_heap_floor opcode s low Code NoReset store_read_mark Table Marks Pure Init site x At _).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];destruct Name as[->| ->];reflexivity.
Qed.

Lemma store_read_motion {F}(s x y:state 64 F) site f args ws mid:
code s=guest_table ->reached opcode s site x ->calls_here site f args ->
(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
live_cache x ws mid ->cache_motion s x ->cache_motion x y ->cache_motion s y.
Proof.
intros Code At Call Name Same Mid First Second hp w item next H A B.
pose proof Mid as(h & Ptr & Rest).
pose proof A as(h0 & P & Al & Cap & Data).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(store_read_floor s x (w2n hp) site f args Code
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap))) At Call Name)as(h1 & PH & Low & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in PH;injection PH as <-.
assert(Eq:w=ws).
{ destruct Data as(_ & K & _).
destruct Rest as(_ & _ & _ & Kx & _).
rewrite Same,K in Kx;now injection Kx. }
subst w.
intros b len Min Size Bound Clear.
exact(Second h ws mid next Ptr Mid B b len Min Size (N.le_trans _ _ _ Bound Low)
(First hp ws item mid H A Mid b len Min Size Bound Clear)).
Qed.
End Qz313a.

Module Qz313b.
Import Qz30c9 Qz30cb Qzd65.
Import Qze93 Qz473.
Import Qz3121 Qz3123 Qz3126 Qz1684 Qz159.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qzd65 Qz133c Qz21bc Qz1f0d Qz21de Qz21ab Qz20f7 Qz22ec Qz22eb Qz182f Qz26ec Qz215b Qz1c32 Qz1c11 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz1d10 Qz1eef Qz1899 Qz189f Qz44f Qz1f4a Qz1a9 Qzde Qz8b1 Qz127b Qz23 Qz1aac Qz1aad Qzd52 Qz1aff Qz1c2b Qzf21 Qz18 Qz186f Qz2ac Qz248f Qz5d5 Qz31e Qz81 Qz129a Qz54 Qz55 Qz249e Qz22f1 Qz3128 Qz2fd9 Qz2498 Qz249a Qz247b Qz3068 Qz306a Qz308e Qz3122 Qz30b5 Qz3130 Qz3131 Qz3137 Qz303d Qz3125 Qz3139 Qz24b1 Qz1981 Qze3 Qze97 Qzf0d Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz2332 Qz6a5 Qz22e7.
Import Qz30b7 Qz313a.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_dispatch_floor input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->store_memory lower s ev rec ->placed_frame_buffer s ev ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
reserved_chain s bs tx msg fence first frames ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(forall h site x args,reached frame_dispatch_call s opcode h ->lreach opcode h site x ->
calls_here site(strlit "set_storage")args ->forall hp,heap_ptr_at x hp ->low<=w2n hp) ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low ->
(floored_live t bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low /\Qz30c9.account_snapshot s t bs tx) /\
((forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t).
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge RuntimeEnd LowAt LiveS.
set(P0:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low).
pose proof X as(St & (Act & _) & Place).
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.

destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(Order & ws & item & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first frames ws item kb Storage Owner Res ltac:(lia) Cache)as Init.
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & Name & _).
enough(Branch:forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame z) ->
((store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames) /\cache_motion s z) /\P0 z /\Qz30c9.account_snapshot h z bs tx) /\
startup_stack z ev rec).
{ split.
- refine(history_floor_store_return s t ev rec bs pl rows n bo arr tx log buf msg fence first addr0 low
Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Before After _ Run).
intros h z r At E Body Flow Returned.
destruct(Branch h z r At E Body Flow Returned)as((_ & Post & Snap) & Stack).
exact(conj(conj Post(account_snapshot_trans s h z bs tx
(account_snapshot_frame s s h bs tx E(account_snapshot_start s bs tx)) Snap)) Stack).
- intro Back.
destruct(store_bundle_return s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)
Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Before After Name
(fun h z r At E Body Flow Returned=>let Q:=Branch h z r At E Body Flow Returned in conj(proj1(proj1 Q))(proj2 Q)) Run)as(Post & Motion).
split;[|exact Motion].
refine(store_bundle_exit t bs pl rows n bo arr tx log buf msg fence first frames ws kb (chain_regions s frames) Post _).
intros p r In b len Alloc;exists p,r;exact(conj In(Back p r In b len Alloc)). }
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).

assert(Start:store_scratch s ev rec l z).
{ refine(store_scratch_body s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) _ Body Flow ltac:(lia)).
split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) E) Cell). }

assert(Writers:forall site args x body ls rt v y,
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Qz81.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(setter_epilogue h x y z site args body ls rt v r (proj1 Mh) Body Flow Lex Here En Writer)
as(ret & u & fin & Result & U0 & Cu & Ep & Z).
refine(setter_tables_back y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep
(eq_trans(Returned ret Result)Z) _ _ RuntimeEnd).
- unfold active_child;rewrite <-(f_equal (@globals 64 _) Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(executing_stack_floor s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:(store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames) /\cache_motion h z) /\P0 z /\Qz30c9.account_snapshot h z bs tx).
{ destruct Post as((Out & Motion) & LiveZ);exact(conj(conj Out(cache_motion_frame s h z z E eq_refl Motion))LiveZ). }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_floor_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws (chain_regions s frames) lower r addr0 low
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Before Buffer After
(fun site x Lex=>All site x (lreach_reached _ _ _ _ Lex))
_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here ((Pre & Prior) & LiveX & SnapX) En RunY EndY.
set(BundleY:=store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)).
assert(Still:BundleY /\ (forall origin,cache_motion origin x ->cache_motion origin y) ->BundleY /\cache_motion h y).
{ intros(R & T);exact(conj R(T h Prior)). }
assert(ReadStep:(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
((forall ad lo,floored_live (set_locals ls(dec_clock x)) bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
floored_live y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo /\Qz30c9.account_snapshot (set_locals ls(dec_clock x)) y bs tx) /\
BundleY /\cache_motion x y) ->(BundleY /\cache_motion h y) /\P0 y /\Qz30c9.account_snapshot h y bs tx).
{ intros NameF (Next & R & Transfer).
split.
2:{ destruct(Next addr0 low (floored_live_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveX))as(Ry & Sy).
exact(conj Ry(account_snapshot_trans h (set_locals ls(dec_clock x)) y bs tx
(account_snapshot_frame h x (set_locals ls(dec_clock x)) bs tx eq_refl SnapX) Sy)). }
destruct Pre as(_ & nowitem & _ & _ & (_ & Prefix) & _).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Wsx & _).
assert(Wsh:FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Name. }
exact(conj R(store_read_motion h x y site f args ws nowitem (proj1 Mh)
(lreach_reached _ _ _ _ Lex) Here NameF (eq_trans Wsx (eq_sym Wsh)) (proj1 Prefix) Prior Transfer)). }
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Lh.
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[apply Still|].
+ refine(store_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(chain_regions s frames) site args body ls rt v Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY).
+ destruct(history_floor_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(chain_regions s frames) site args body ls rt v Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY addr0 low LiveX)as(Ry & Sy).
exact(conj Ry(account_snapshot_trans h x y bs tx SnapX Sy)).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia) Space Order (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Lex Here En)
as(-> & _ & _ & Ready & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
apply(ReadStep(or_intror eq_refl));refine(store_read_motion_floor (function_body guestFn_get_storage_original) input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v (chain_regions s frames)
D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_introl eq_refl) RunY _ _).
+ rewrite Run;exact Time.
+ exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:store_source s bs pl rows n bo arr tx log builder msg fence first Gd /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it (proj1 Cache)(proj1 C0))as(_ & ->).
pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _ & _ & _ & _ & J & _) & _).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split;[exact Rows|intros q I p len c sz Part;exact(Sep q I p len c sz (or_intror(or_intror Part)))]. }
assert(L0:remaining_links h tx).
{ apply(proj2(call_records_frame s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
split;apply Marks;cbn;tauto. }
assert(Initial:separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it (proj1 Cache)(proj1 C0))as(_ & ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split.
+ exact(rows_frame_step s h bs pl rows n bo arr tx first log kb address builder msg fence first (w2n tx) inner Before After E
(storage_buffer_rows s bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first (w2n tx) inner ltac:(lia) Rows)).
+ intros q I p len c sz Part;exact(Sep q I p len c sz (or_intror(or_intror Part))). }
assert(Tracked:tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd)).
{ split.
- split;[exact(read_indexes_state_frame s h bs tx E (proj2(proj2 Ix)))|].
destruct Initial as(_ & prior & a & lo & inner & OK & Rows & _).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(preserve_reservations_frame h h bs tx msg fence first eq_refl)|].
destruct(readable_target_frame bs tx msg fence first s h ev E Target)
as(p & value & Pm & Cm & KeyAt & _).
rewrite Gas,Ptr in Pm;injection Pm as <-.
rewrite Gas,Cell in Cm;injection Cm as <-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:active_warm_driver bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(executing_stack_floor s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:live_lookup_core s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site (proj1(proj1 St)) Warm Core Links Target U Pair Cut Ms (proj2 Source) (proj1 Source) h At E kb cm addr K
(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Join:((forall ad lo,(forall hp,heap_ptr_at x hp ->lo<=w2n hp) ->
floored_live x bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
floored_live y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo /\Qz30c9.account_snapshot x y bs tx) /\
BundleY /\ (forall origin,cache_motion origin x ->cache_motion origin y)) ->(BundleY /\cache_motion h y) /\P0 y /\Qz30c9.account_snapshot h y bs tx).
{ intros(Next & Old);destruct(Next addr0 low (LowAt h site x args At Lex Here) LiveX)as(Ry & Sy).
exact(conj(Still Old)(conj Ry(account_snapshot_trans h x y bs tx SnapX Sy))). }
apply Join;refine(store_write_site_with_floor input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first (chain_regions s frames) addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia) Mh Fr Ev K ltac:(lia) Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After _ RunY EndY (Writers site args x body ls rt v y Lex Here En RunY) Pre).
refine(setter_prefix h z ev bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd) lower r site x args
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Buffer After (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
_ Tracked Body ltac:(lia) Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0) Tx). }
destruct(current_from_tracked input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Buffer Initial Tracked Lex Here En)
as(-> & Arg & Rem & Ready).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
apply(ReadStep(or_introl eq_refl));refine(store_read_motion_floor read_storage_body input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v (chain_regions s frames)
D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_intror(conj eq_refl(conj Buffer(conj Rem (All site x (lreach_reached _ _ _ _ Lex)))))) RunY Cut _).
exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
}
split;[|split;[|exact(account_snapshot_start h bs tx)];exact(floored_live_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E LiveS)].
split.
2:{ intros hp0 ww prev0 post0 H0 AA0 BB0.
destruct(live_cache_unique h ww prev0 ww post0 AA0 BB0)as(_ & ->).
intros b0 len0 Min0 Size0 Bound0 Clear0;exact Clear0. }
refine(store_operand s h bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames) Before After _ Init).
split;[exact(f_equal (@globals 64 _) E)|split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]]].
intros;now rewrite(f_equal (@memory 64 _) E:memory h=memory s).
Qed.

Theorem store_dispatch_rows input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->store_memory lower s ev rec ->placed_frame_buffer s ev ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
reserved_chain s bs tx msg fence first frames ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
w2n sponge_frontier<=w2n bs ->
preserves_regions s t bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t.
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Back Sponge Regions.
pose proof Storage as(_ & _ & _ & addr0 & low & prior & _ & R & _).
destruct(Regions (message_table_regions bs pl rows n bo arr tx log builder fence first)(proj1 L))as(more & Rt & Sub).
refine(proj2(store_dispatch_floor input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 0
D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge
(runtime_subset t bs tx msg fence first _ more Rt Sub) _ (ex_intro _ prior(conj R _))) Back).
- intros;apply N.le_0_l.
- intros q H;apply N.le_0_l.
Qed.
End Qz313b.

Module Qz313c.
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
Import Qz133c Qz21bc Qz22eb Qz182f Qz8b7 Qz189f Qz44f Qz1f4a Qz1a9 Qz3d1 Qz8b1 Qz127b Qz23 Qzd52 Qz18 Qz1374 Qz5d5 Qz81 Qz54 Qz234c Qz248c Qz2fa5 Qz2488 Qz3068 Qz313b Qz2faa Qz2fac Qz30bd Qz1981 Qzf0d Qz5 Qz1e Qz2332 Qz22e7.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem store_storage_head input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
placed_frame_buffer s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->caller_table_links s ->lower<=clock t ->store_memory lower s ev rec ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets (e & rr & aa & ak & _ & _ & _ & L) Buf Journal Stack (regions & Owned & All) Links Time Memory Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as T.
refine(store_dispatch_rows input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
D Site Fetch Run X Fr Gap (proj2 L) U P Links T Time Memory Buf Before GapKey After Old _ Reserved0 Back Sponge Move).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
Qed.
End Qz313c.

Module Qz313d.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz133c Qz21bc Qz22eb Qz1c32 Qz8b7 Qz1893 Qz189f Qz44f Qz1a9 Qz3d1 Qz8b1 Qz127b Qz23 Qzd52 Qz18 Qz1374 Qz136c Qz2ac Qz248f Qz5d5 Qz81 Qz54 Qz2fba Qz234c Qz2498 Qz2337 Qz248c Qz303e Qz3067 Qz2fa5 Qz2488 Qz3068 Qz24b2 Qz249b Qz2faa Qz2fac Qz30bd Qz24b1 Qz2302 Qz1659 Qz1981 Qzf0d Qz5 Qz1e Qz2332 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem store_storage_packets input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
live_lookup_core s ->active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
placed_frame_buffer s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->caller_table_links s ->lower<=clock t ->store_memory lower s ev rec ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets IxLive ActWarm Buf Journal Stack Owner Links Time Memory Fetch Run Move Nest X Reserved0 Old.
pose proof ActWarm as(e & rr & aa & ak & _ & _ & _ & L).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
set(builder:=BuilderKeyBuffer buf)in *.
assert(Clear:high_cache_gap s msg ((ev,rec)::tail)).
{ intros ws it Live p r I base len Rel;exact(proj1(proj2(proj2 Old)) Reserved0 ws it Live p r I base len (or_introl Rel)). }
assert(Source:store_source s bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))).
{ destruct Old as(Cache & Loc & High & Write).
assert(Access:Qz2fba.access_evidence bs pl rows n bo arr tx log builder msg fence first s ((ev,rec)::tail) 85).
{ refine(access_registered s _ bs pl rows n bo arr tx log buf msg fence first 85 Cache Loc (fun _=>Clear) (fun _=>Reserved0) _).
intros _;destruct Write as(address & lo & prior & BelowPrior & State & Floor & Gap0).
exists address,lo,prior;refine(conj (N.le_trans (w2n log) (w2n tx) lo ltac:(lia) BelowPrior)(conj State(conj Floor _))).
intros hp0 q Hp Ready Reg b0 len c sz Watch Seg;apply(Gap0 hp0 q Hp Ready Reg b0 len c sz);[|exact Seg].
destruct Watch as[(Rsv & p & r & I & Rel)|Cache0];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]]. }
destruct Access as[(ws & it & W & Low & Place & Case)|(_ & Case)];[|exact(proj1(Case eq_refl))].
destruct(Case eq_refl)as(floor & kb & address & lo & inner & Guard & Rows).
exact(store_from_low_cache s bs pl rows n bo arr tx log builder msg fence first ws it floor kb address lo inner _
W Low Place ltac:(lia) Rows Guard). }
pose proof(proj1 X)as Entry.
pose proof(dispatch_store_duties input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive
(readable_target_frame bs tx msg fence first x s ev Eq Target) U P (path_mapped _ _ _ _ M Site)
Sponge Before After
(store_driver_from_source input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive Links
(readable_target_frame bs tx msg fence first x s ev Eq Target) U P (path_mapped _ _ _ _ M Site)
Journal ltac:(rewrite Run;exact Time) Source))as Duties.

refine(packet_sstore input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap (proj2 L) U P Time Memory Nest Buf Reserved0 Move
(handler_table_duties input ctxt s0 k lower s ev rec msg D Site U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site) (ordinary_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail)) Duties))
_).
intros p r I base len Rel watch Cell.
refine(store_sites_with_original s lower ev rec msg watch
(packet_at_original input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first ((ev,rec)::tail)
D Site ActWarm (proj1 Source) Reserved0 Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH) site args x' body ls rt v z Lex Call Q En Run' Time') watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard Reserved0 p r I base len Rel)as Away.
destruct Reserved0 as(owns0 & RT & Above).
destruct(Above p r I base len Rel)as(Own0 & High).
exists (watched_region base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(runtime_table_restriction s bs tx msg fence first owns0 _ _ RT).
intros b0 n0 (-> & ->);exact Own0.
- refine(conj (conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(rows_frame_step x' (set_locals ls(dec_clock x')) bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as Ta.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH (proj1(proj1 Entry)) ActWarm IxLive Ta (proj1 Source))
as(_ & kb & cm & target & _ & _ & Kb & _ & _ & PtrH & CellH & _).
exact(proj2(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive Links Ta U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site) Journal Source
h AtH EqH kb cm target Kb PtrH CellH site (strlit "get_storage") args x' body ls rt v z
(or_intror(or_intror eq_refl)) Lex Call En Run' Time') eq_refl watch).
Qed.
End Qz313d.

Module Qz313e.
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
Import Qz21bc Qz1c09 Qz20d6 Qz21ab Qz2151 Qzd4 Qzd52 Qz1390 Qz3068 Qz22f1 Qz1f38 Qzf0d Qz5 Qz670 Qzc08 Qz8f2 Qzc06 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition same_cache {F}(s t:state 64 F) bs tx msg :=
forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs.

Definition cache_high_word {F}(s:state 64 F)bs tx log msg fence first a:=
(exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\w2n(block_key_address bs)+64<=w2n b /\
segment_apart log journal_bytes b len /\contained_word b len a).

Definition cache_watch {F}(s:state 64 F)bs tx log msg fence first a:=
(exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
w2n ws<=w2n a /\w2n a+8<=w2n bs) \/
cache_high_word s bs tx log msg fence first a.

(* The ownership bound on the final order array suffices for the
   post-state heap limit. No global heap monotonicity theorem is needed. *)
Theorem watched_cache {F}(s t:state 64 F) bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
preserves_regions s t bs tx msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,cache_watch s bs tx log msg fence first a ->memory t a=memory s a) ->
same_cache s t bs tx msg.
Proof.
intros ((ws & item & Gaps & Place & Cache & Tables) & Loc & _) Move G Dom Byte Keep w q C _ _.
destruct(live_cache_unique s ws item w q Cache C)as(-> & ->).
destruct(Move _ Tables)as(more & Rt & Sub).
destruct Rt as(stop & _ & _ & _ & Pt & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Loc _ _ Cache).
pose proof(cache_slot_below_block s _ bs _ Cache Place)as(_ & Span).
destruct Cache as(hp & H & A & Max & Low & R).
pose proof R as(Bind & (_ & Slot) & _ & Room & Ready).
split.
- assert(Frame:witness_storage_cache t hp ws item).
{ refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) G Dom Byte _).
intros b len addr Seg Cell;apply Keep.
destruct Seg as[(-> & ->)|Seg].
- left;exists ws;split;[exact Bind|unfold contained_word in Cell;lia].
- destruct(proj1(Gaps b len Seg))as[Below|Above].
+ pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
left;exists ws;split;[exact Bind|unfold contained_word in Cell;lia].
+ right;eexists;exists b,len;exact(conj Tables(conj (or_intror(or_intror Seg))(conj Above(conj(Loc b len Seg)Cell)))). }
exists stop;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct Frame as(B & WordAt & Size & Old & Base & Width & Wide & Min & Ak & An & Ao & End & Shape).
do 11 (split;[assumption|]);split;[|exact Shape].
assert(Last:more (array_order(table_arrays_at item)) ((array_capacity(table_arrays_at item)+1)*8)).
{ apply Sub;right;right;right;right;right;split;reflexivity. }
exact(proj2(proj2(Bounds _ _ Last))).
- destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros addr Lo Hi;apply Keep;left;exists ws;split;[exact Bind|lia].
Qed.
End Qz313e.

Module Qz313f.
Import Qz1899.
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
Import Qz1f0e Qz1c32 Qz1f2c Qzd4 Qz1d10 Qz152d Qz1387 Qz1528 Qz184e Qz1a9 Qzde Qz1aac Qz1aad Qzd52 Qz18 Qz2ac Qze93 Qz81 Qz55 Qz30bd Qz5 Qz1e.
Import Qz22e7 Qz6a5 Qz129f.
Import Qz21bc Qz30b6 Qz3068 Qz22f1 Qz1c09 Qz1f38 Qz1981 Qz1377 Qz8b7 Qz189f Qz1374 Qz188a Qz1893.
Import Qz22f0 Qz8f2 Qz670.
Import Qz313e Qz3067 Qz17c Qz1ef9.
Import Qz1f4a.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Recover the scratch key locations at dispatch itself. The caller
   need not be a system transaction. *)
Theorem receipt_tstore_rows input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
caller_table_links s ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
(forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=fun y:state 64 HostMemory.HostMemory=>forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory s a).
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y _ Mem Old ws Bind a L U;rewrite Mem;[exact(Old ws Bind a L U)|].
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ exact(conj(proj1 Result)(proj1(proj2 Result))). }
refine(placed_rows_dispatch Q Keep Qz1e.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) Site Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M Hit Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Lo ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & _ & Same & St).
split;[exact Ry|split;[|exact St]].
intros ws Bind a L U;rewrite Same;[now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s)|].
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s ws kb D Site Bind Key)).
pose proof(proj1 Order).
split;[right;lia|split;[left;lia|split;[lia|]]].
exists (n2w 88:word 64),(w2n bs+80-88);split.
- left;left;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem receipt_tstore_storage input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
w2n log+journal_bytes<=w2n tx ->caller_table_links s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
(forall a,cache_high_word s bs tx log msg fence first a ->memory t a=memory s a) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start M Site After Links Fetch Run Move Nest X Reserved0 Old Back High.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec (proj1 X))as Low.
refine(storage_rows_motion s t bs pl rows n bo arr tx log buf msg fence first _ _
Old _ Move _ _).
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(watched_cache s t bs pl rows n bo arr tx log buf msg fence first _ Old Move _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)
(proj1(path_mapped _ _ _ _ M Site)) eq_refl _ _ Run).
+ intros a [(ws & Bind & L & U)|Above];[|exact(High a Above)].
destruct Old as(_ & _ & _ & address & lo & prior & _ & R & Fl & _).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(items & Prev & _).
exact(proj2(receipt_tstore_rows input ctxt s0 k s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first first (n2w 0) address lo items D M Site After Fr Gap Low (proj1(proj1 X)) Links Prev Fetch Run) ws Bind a L U).
- intros address lo items R.
exact(proj1(receipt_tstore_rows input ctxt s0 k s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first first (n2w 0) address lo items D M Site After Fr Gap Low (proj1(proj1 X)) Links R Fetch Run)).
- intros _ p r I b len Part;split;[exact Reserved0|exists p,r;exact(conj I(Back p r I b len Part))].
Qed.
End Qz313f.

Module Qz3140.
Import Qz30de Qz30c9 Qz30cb.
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
Import Qz1ef9 Qz1f0c Qz2212 Qz1cfe Qz20f7 Qz218c Qz1f0e Qz1c32 Qz8b7 Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3c8 Qz3e4 Qz184e Qz1a9 Qz2c2 Qzde Qz8b1 Qzd52 Qz473 Qz18 Qz2c Qz2ac Qz10 Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz1576 Qz165f Qz5 Qzc08 Qz1c5c Qz1c5d Qz1010 Qzc Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(item:table_instance)(L:list table_instance).
Local Abbreviation Step:=(@destruction_state F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Same:=(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After).
Definition tracked_state (x:state 64 F):=Step x /\account_snapshot s x bs tx.
Lemma tracked_same (x y:state 64 F):state_frame y=state_frame x ->tracked_state x ->tracked_state y.
Proof.
intros E (Sx & Snap);exact(conj(Same x y E Sx)(account_snapshot_frame s x y bs tx E Snap)).
Qed.
Lemma tracked_cells (x y:state 64 F):
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
tracked_state x ->account_snapshot s y bs tx.
Proof.
intros D B Keep (((prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) & Snap).
refine(account_snapshot_trans s x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first _ RM (fun _ _ W=>W) D B _)).
intros a _ End _ _;exact(Keep a End).
Qed.

Definition tracked_writers main (start:state 64 F) lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z /\account_snapshot x z bs tx.

Theorem tracked_return main (start t:state 64 F) lower ev rec:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->Step s ->tracked_writers main start lower ->
evaluate(frame_dispatch_call,s)=(None,t) ->tracked_state t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->tracked_state y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_flow h y ev tracked_state r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _ Data Inv;split.
+ exact(destruction_move bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z Data (proj1 Inv)).
+ destruct Data as(_ & D & B & W);exact(tracked_cells x z D B W Inv).
- intros site f args x p ls rt v z Name At Here (Px & Snap) Call0 Eval Time0.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px Call0 Eval Time0)as(Post & Next).
exact(conj Post(account_snapshot_trans s x z bs tx Snap Next)).
- exact(tracked_same s h Eq(conj Seed(account_snapshot_start s bs tx))). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
set(Q:=fun y:state 64 F=>tracked_state y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(tracked_same x y SF W)|].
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
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(tracked_same z (set_locals(locals s)z) eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(tracked_same last t Fin).
pose proof(tracked_same z entry eq_refl Qz)as Entry.
split;[|exact(tracked_cells entry last Dom Be (fun a End=>Words a ltac:(lia)) Entry)].
destruct Entry as((Rows & Place & Cache) & _).
split.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last exception_fn _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros;apply Words;lia.
+ split.
{ refine(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia. }
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
* intros key I;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros;apply Words;lia.
Qed.
End Layout.
End Qz3140.

Module Qz3141.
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
Import Qz21bc Qz1c09 Qz263a Qz218c Qz26ec Qz8b7 Qz189f Qz156b Qz184e Qz1f4a Qz3d1 Qz1b51 Qz1374 Qz2fbb Qz248b Qz2489 Qz248c Qz2488 Qz3068 Qz306a Qz308e Qz1828 Qz670 Qzc08 Qz159.
Import Qz30b7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem destruct_storage_exit (s t:S) ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb:
let frames:=(ev,rec)::tail in let builder:=BuilderKeyBuffer buf in
current_chain s ev rec tail ->nested_frames root stack frames ->
xinv ev rec tail l s ->heap_ptr_at s hp ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
preserves_regions s t bs tx msg fence first ->
destruct_headers s t bs tx msg fence first ev hp ->
rj_inv s ev rec tail l bs tx msg fence first t ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames) ->
(forall item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall q,List.In q inner ->apart_from(fun b len=>chain_regions s frames b len \/cache_regions ws item b len)q) ->
(forall b len,chain_regions s frames b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t.
Proof.
intros frames builder C N X Ptr Floor Owner Order Move Headers Post
(_ & item & address & inner & Pl & Gaps & Loc & High & Rows & Sep) Step.
destruct(Step item address inner Pl Rows Sep High)as(Pt & Next).
split.
2:{ refine(cache_motion_witness s t ws item item (proj1(proj2 Pl)) (proj1(proj2 Pt)) _).
intros base Top b len _ _ _ Clear;exact Clear. }
destruct(destruct_packet_post s t ev rec tail l root stack bs tx msg fence first hp C N X Ptr Floor Owner Order Move Headers Post)
as(_ & (owns & R & All) & _).
pose proof X as(_ & (_ & Tl & _) & _).
destruct Post as(Xt & _ & Obs).
pose proof(proj1(proj1 Xt))as St.
pose proof(chain_regions_exit s t ev rec tail root stack C N St Obs)as Ct.
destruct Headers as(Del & Log).
assert(Back:forall b len,packet_allocations t ev b len ->
packet_allocations s ev b len \/w2n hp<=w2n b).
{ intros b len [D|(q & c & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c;auto 8|now right]. }
assert(Old:packet_segments s (fun b len=>chain_regions s frames b len \/w2n hp<=w2n b)).
{ intros e r rest Ch p v I b len Item;left;exact(chain_regions_seed s ev rec tail C e r rest Ch p v I b len Item). }
assert(Carry:packet_segments t (fun b len=>chain_regions s frames b len \/w2n hp<=w2n b)).
{ refine(packet_survivor s t ev rec tail root stack _ C N Tl Old St Obs _).
intros b len P;destruct(Back b len P)as[A|Fresh];[left;exists ev,rec;split;[left;reflexivity|exact A]|now right]. }
refine(store_bundle_exit t bs pl rows n bo arr tx log buf msg fence first frames ws kb (chain_regions t frames) _ _).
2:{ intros p r I b len P;exists p,r;auto. }
split.
{ refine(runtime_subset t bs tx msg fence first _ owns R _).
intros b len (p & r & I & P);exact(All ev rec tail Ct p r I b len P). }
exists item,address,inner;refine(conj Pt(conj Gaps(conj Loc(conj _(conj Next _))))).
- intros b len (p & r & I & P) c k Seg.
destruct(Carry ev rec tail Ct p r I b len P)as[A|Fresh];[exact(High b len A c k Seg)|right].
pose proof(proj1(proj2 Pl))as(h & H & _ & _ & Min & Ready).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(N.le_trans _ _ _ (proj2(proj2(cache_regions_fit s hp ws item Min Ready c k (or_intror Seg))))Fresh).
- intros q I b len c k [ (p & r & Hit & P)|Watch] Seg;[|exact(Sep q I b len c k (or_intror Watch)Seg)].
destruct(Carry ev rec tail Ct p r Hit b len P)as[A|Fresh];[exact(Sep q I b len c k (or_introl A)Seg)|right].
destruct Rows as(_ & (_ & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I h old fresh warm Lay))as Rq.
pose proof(proj1 Lay)as H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(N.le_trans _ _ _ (ready_segments_below s hp q c k Rq Seg)Fresh).
Qed.
End Qz3141.

Module Qz3142.
Import Qz30ca Qz30c9 Qz4a Qzd4.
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
Import Qz1c09 Qz249c Qz20b4 Qz20f7 Qz1f47 Qz2151 Qz8b7 Qz1f4a Qzd52 Qz1ba Qz1321 Qz30de Qz1981 Qze97 Qz1828 Qzf0d Qz5 Qz670 Qzc08 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Lemma log_cells_snapshot {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
memaddrs t=memaddrs x ->be t=be x ->
(forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a) ->
account_snapshot x t bs tx.
Proof.
intros (_ & _ & _ & BT & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Gr & _) Dom Byte Keep.
refine(sparse_account_snapshot x t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply Keep;left;left.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- intros row Member.
assert(InGroup:List.In row ((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Gr row InGroup))|].
intros b len a Part Cell;apply Keep;left;right;right;right;exists row,b,len;auto.
Qed.

(* A call summary names the writable parts of the old packet.
   Fresh heap allocations need no individual frame lemmas. *)
Theorem packet_write_placed {F}(s x t:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L
(X:word 64->N->Prop) cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n log+journal_bytes<=w2n tx ->
(forall q,List.In q L ->apart_from(packet_allocations s ev)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
Step x ->heap_ptr_at x cursor ->heap_ptr_at t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->packet_allocations s ev base len /\w2n msg+176<=w2n base /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->Step t /\account_snapshot x t bs tx.
Proof.
intros builder Step After SepRows SepCache (Rows & Placed & Cache) Ptr Pt Al Span Dom Byte Keys Owned Frame.
destruct(cache_slot_below_block x ws bs item(proj1 Cache)Placed)as(Base & Woff).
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
split;[|exact(log_cells_snapshot x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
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
pose proof(SepRows r I d size b len (proj1(Owned d size Hit)) Seg)as Clear.
unfold segment_apart in Clear;unfold contained_word in Cell;lia.
- split.
{ apply(cache_placed_slab x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a _ Low;apply Frame;[lia|];intros b k U;destruct(Owned b k U)as(_ & Above & _);lia. }
split.
+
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
-- lia.
-- pose proof(SepCache d size Alloc base len Seg)as Away;unfold segment_apart in Away;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K))).
Qed.
End Qz3142.

Module Qz3143.
Import Qz30c9.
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
Import Qz220a Qz224d Qz2615 Qz2212 Qz182f Qz101e Qz2f2 Qzd4 Qz3 Qz2b5 Qz1369 Qz3e4 Qz1f4a Qzde Qz1376 Qz8b1 Qzd52 Qz1b3d Qz18 Qz649 Qz2ac Qz3d2 Qz31e Qz81 Qz30de Qz3142 Qz1981 Qz1377 Qz5 Qz670 Qzc08 Qz64c Qz1010 Qz149 Qzd3 Qz159 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_call_placed {F}(s h x t:state 64 F) pl rows n bo arr log buf address lo kb ws item L ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=@destruction_state F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall q,List.In q L ->apart_from(packet_allocations s ev)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
preserves_reservations s x bs tx msg fence first ->Q x ->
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
Q t /\account_snapshot x t bs tx.
Proof.
intros Q Before After SepRows SepCache Pres Old M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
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
assert(FromY:Q t /\account_snapshot y t bs tx).
2:{ exact(conj(proj1 FromY)(account_snapshot_trans x y t bs tx
(account_snapshot_frame x x y bs tx eq_refl(account_snapshot_start x bs tx))(proj2 FromY))). }
refine(packet_write_placed s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L (relocated_segment s ev) cursor top
After SepRows SepCache (destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y eq_refl Old)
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
End Qz3143.

Module Qz3144.
Import Qz30da Qz30c9 Qz30cb Qzd65.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz1cfc Qz221f Qz2126 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz23 Qzd52 Qz12bc Qz18 Qz186f Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz30de Qz30cf Qze3 Qz5 Qz1010 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem alive_rows_placed input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\Qz30c9.account_snapshot en z bs tx.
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
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
destruct(read_optional_snapshot input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge (proj1 I) target (or_introl(conj Kp Kb)) eq_refl)as(Ry & Sxy).
assert(Mid:C y).
{ destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows & Place & Cache).
split.
- exact(optional_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows).
- exact(dispatch_optional_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Layout Sponge target (or_introl(conj Kp Kb)) eq_refl Cache Place). }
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

Theorem destruction_alive input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z /\Qz30c9.account_snapshot x z bs tx.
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
destruct(alive_rows_placed input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w ws item items
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old) Run)as(Z & Snap).
exact(conj Z(account_snapshot_trans x y z bs tx
(account_snapshot_frame x x y bs tx eq_refl(account_snapshot_start x bs tx)) Snap)).
Qed.
End Qz3144.

Module Qz3145.
Import Qz30c9 Qz30d7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1cfc Qz229a Qz24c9 Qz2244 Qz22eb Qz182f Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz1a9 Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz185f Qz185e Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz30de Qz30d0 Qz203d Qze3 Qz5 Qz1010 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruction_getter input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z /\Qz30c9.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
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
destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rows & Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Mode:account_key_phase true y tx key /\ account_block_key y bs key \/
table_resident_key_at y tx 8 20 key /\table_resident_key_at y bs 72 20 key).
{ destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
left;exact(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode).
- right;exact(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I))). }
destruct(dispatch_getter_rows_placed input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v ws item kb
D M0 Sys Path U P (conj Cache Rows) Before After Sponge Work Mode A Run Bound)as(Next & Live).
split;[exact(conj Live Next)|].
refine(account_snapshot_trans x y z bs tx
(account_snapshot_frame x x y bs tx eq_refl(account_snapshot_start x bs tx)) _).
refine(get_account_snapshot input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound Sponge I key _ A).
destruct Key as[Sep|NewKey];[now left|right].
exact(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) NewKey).
Qed.
End Qz3145.

Module Qz3146.
Import Qz30c9 Qz30f6.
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
Import Qz1cfc Qz221f Qz218f Qz2188 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzd52 Qz18 Qz1374 Qz2ac Qz31e Qz81 Qz30de Qz1cfb Qz5 Qzc08 Qz1010 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(item:table_instance)(items:list table_instance).
Local Abbreviation Step:=(@destruction_state F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruction_warm (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z /\Qz30c9.account_snapshot x z bs tx.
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
destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rs & Cs).
split.
2:{ exact(account_snapshot_trans x y z bs tx
(account_snapshot_frame x x y bs tx eq_refl(account_snapshot_start x bs tx))
(warm_address_snapshot y z ev bs pl rows n bo arr tx log builder msg fence first a _ v
Fr RM Mx Act S168 S152 Key Run)). }
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) Before After Rs).
- exact(warm_address_placed y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End Qz3146.

Module Qz3147.
Import Qz3140 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz22eb Qz8b7 Qz3 Qz44f Qz1a9 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz3144 Qz30de Qz3145 Qz3146 Qz5 Qzc08 Qz1010 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Cases.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb ws:word 64)
(item:table_instance)(items:list table_instance).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Definition destruction_leaf lower f:Prop:=
forall h site args x body ls rt v z,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site f args ->Step x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z /\account_snapshot x z bs tx.

Theorem destruction_cases input ctxt s0 k root stack ev rec tail l a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped s ->bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
destruction_leaf lower (strlit "move_ether") ->
destruction_leaf lower (strlit "emit_transfer_log") ->
destruction_leaf lower (strlit "htab_set") ->
tracked_writers s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items frame_dispatch_call s lower.
Proof.
intros D start Sys U P Floor Before After Cache M B Loc Order Move Emit Del.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruction_warm s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(destruction_alive input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old).
- exact(destruction_getter input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Move h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Del h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Cases.
End Qz3147.

Module Qz3148.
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
Import Qz1cfc Qz224a Qz2212 Qz2249 Qz24e2 Qz2217 Qz24d3 Qz24d5 Qz22eb Qz182f Qz1f47 Qz2585 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1f4a Qz1a9 Qz1376 Qz8b1 Qz23 Qz24e6 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz3143 Qz3147 Qze3 Qz1828 Qz5 Qz670 Qz12ab Qzc08 Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruction_deletion input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
(forall q,List.In q items ->apart_from(packet_allocations s ev)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
reached Qz1e.entry_call boot main s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruction_leaf s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower (strlit "htab_set").
Proof.
intros D boot main builder Log SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rt) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(emit_relocation_step input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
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
destruct(indexed_readable_destruct_deletion_input input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(deletion_call_placed s h x z pl rows n bo arr log buf address lo kb ws item items ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qz3148.

Module Qz3149.
Import Qz3142 Qz30c9.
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
Import HostMemory.
Import Qz1ef9 Qz1c09 Qz2207 Qz21fc Qz2632 Qz249c Qz2630 Qz21fe Qz20b4 Qz20f7 Qz1f47 Qz256e Qz2151 Qz8b7 Qzd4 Qz3 Qz17c Qz2b5 Qz1f4a Qzde Qz1376 Qz8b1 Qzd52 Qz1321 Qz18 Qz2ac Qz81 Qz30de Qz1828 Qz5 Qz670 Qzc08 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Theorem emitter_placed input ctxt s0 k (s:state 64 HostMemory.HostMemory) x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->
reserved_log s bs tx msg fence first ev ->
(forall q,List.In q L ->apart_from((packet_allocations s ev))q) ->
(forall b len,(packet_allocations s ev) b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
pending_reservations s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t /\account_snapshot x t bs tx.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Res SepRows SepCache Pres (Rows & Placed & Cache) Run.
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
D M Visit Fr E Ex Live Slot Head After Res (Pres (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))) Lay Cell Run). }
destruct(cache_slot_below_block x ws bs item Cx Placed)as(Base & Off).
assert(Older:forall a,w2n a+8<=w2n hp ->
(forall data cap,gas_cell s l 0=panSem.Word data ->gas_cell s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->(packet_allocations s ev) data (8*cap) ->
w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
memory t a=memory x a).
{ intros a Low Away.
refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim Low _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size Small Heap.
apply(Away data cap Data Size Small Heap);right;exists l,cap;auto 8. }
assert(Band:forall a,w2n a+8<=w2n bs ->memory t a=memory x a).
{ intros a Low;pose proof Lay as(_ & _ & _ & _ & _ & _ & MF & FH & _).
apply Older;[lia|];intros data cap Data Size Small Heap _.
destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia. }
split;[|exact(log_cells_snapshot x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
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
unfold contained_word in Cell;apply Older;[lia|].
intros data cap _ _ _ _ Chain.
pose proof(SepRows r I data (8*cap) b len Chain Seg)as Away;unfold segment_apart in Away;lia.
- split;[apply(cache_placed_slab x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;auto|].
split.
+ pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame x t hp top ws item C0 (proj1 Span) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_emit_transfer_log,x)(proj1 Mx) eq_refl _ _ Run).
* intros base len a R W.
pose proof(cache_regions_fit x hp ws item Low C0 base len R)as(_ & _ & End).
unfold contained_word in W;destruct R as[(-> & ->)|Seg];[apply Band;lia|].
apply Older;[lia|];intros data cap _ _ _ _ Chain.
pose proof(SepCache data (8*cap) Chain base len Seg)as Away;unfold segment_apart in Away;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K))).
Qed.
End Qz3149.

Module Qz314a.
Import Qz30c9.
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
Import Qz1cfc Qz2212 Qz2249 Qz24e2 Qz2217 Qz24d3 Qz22eb Qz182f Qz1f47 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1f4a Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz30de Qz3147 Qz3149 Qze3 Qz5 Qz670 Qz12ab Qzc08 Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruction_emit input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
(forall q,List.In q items ->apart_from(packet_allocations s ev)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
reached Qz1e.entry_call boot main s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruction_leaf s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower (strlit "emit_transfer_log").
Proof.
intros D boot main builder Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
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

pose proof(emit_relocation_step input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
assert(FromY:(@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items) z /\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(account_snapshot_trans x y z bs tx
(account_snapshot_frame x x y bs tx eq_refl(account_snapshot_start x bs tx))(proj2 FromY))). }
refine(emitter_placed input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After Res SepRows SepCache _
(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old) Call).
intros _ owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
Qed.
End Qz314a.

Module Qz314b.
Import Qz2ac Qz30f3 Qz30c9 Qz30d3 Qze98 Qz670 Qz6a5 Qzc08 Qz159.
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


Lemma snapshot_same_memory {F}(s t:state 64 F)bs tx:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->account_snapshot s t bs tx.
Proof.
intros Mem Dom Byte;split.
- intros spec I z h br R Name Keep;split.
+ unfold gas_cell;rewrite Mem;exact Name.
+ intros b len a Part Cell;rewrite Mem;exact(Keep b len a Part Cell).
- intros X Prev hp r (Base & Width & Wide & Live) Slot b len Seg Early.
refine(Prev hp r (conj Base(conj Width(conj Wide _))) _ b len Seg Early).
+ refine(reusable_contents_frame t s hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) Width eq_refl
(eq_sym Dom) (eq_sym Byte) _).
intros;now rewrite Mem.
+ unfold gas_cell in Slot;now rewrite Mem in Slot.
Qed.

Theorem clear_scan_snapshot {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached clear_storage en storage_clear_delete_call caller ->
account_snapshot en caller bs tx.
Proof.
intros Map (Ready & Reads & Floor & Linked) Order Key High After At.
set(P:=fun s=>account_snapshot en s bs tx).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Snap.
exact(account_snapshot_trans en s t bs tx Snap(snapshot_same_memory s t bs tx (f_equal fst Data) Dom Byte)). }
assert(Seed:P en)by exact(account_snapshot_start en bs tx).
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
refine(account_snapshot_trans en z t bs tx (Same s z eq_refl eq_refl eq_refl Live) _).
refine(tx_mutation_snapshot z t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 24 52 56 32) tab ret (proj1 Tz) ltac:(right;right;now left) Field
(path_mapped _ _ _ _ Map Entered) T _).
left;exists key,(n2w 1);exact(conj K(conj V Run)).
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
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
refine(account_snapshot_trans en s t bs tx Live _).
exact(key_snapshot s t bs pl rows n bo arr tx log builder msg fence first
(proj1 Order) ltac:(lia) Names Domain Byte Words (proj1 Init)).
Qed.
End Qz314b.

Module Qz314c.
Import Qz314b.
Import Qz30f2 Qz1c2f Qzf0d Qz8c5 Qz4f.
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
Import Qzd65 Qz22d7 Qz8b7 Qzd4 Qz3 Qz1 Qz184e Qz4a Qzd52 Qz18 Qz2ac Qz81 Qz30ca Qz30d3 Qz30c9 Qz1c36 Qzdd3 Qze99 Qze97 Qz5 Qz670 Qz1e Qz8f2 Qz6a5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem directory_journal_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first rowfloor kbuf address lo L tab key ret:
mapped s ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address builder msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M (prior & (rn & N & _ & D & _ & R & _) & _) Before After Slot T K Run.
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(returning_jdel_writer_frame (function_body guestFn_jdel) s s t hp log tab key rn ret M H Lim Fit J Cap T K N
(reached_root _ _) Run)as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(snapshot_same_memory s t bs tx (f_equal fst Same) Dom Byte). }
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:runtime_tables_owning en bs tx msg fence first owns).
{ refine(reserved_tables_across_journal s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:gas_cell en tx 32=Word tab).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
refine(account_snapshot_trans s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(account_snapshot_frame en fin t bs tx Ft _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 32 20 24 8) tab rv Pen ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ M AtE) Te _).
now right.
Qed.
End Qz314c.

Module Qz314d.
Import Qz314b Qz314c Qz30c9.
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
Theorem clear_account_snapshot start u t ret L ws item kb:
mapped start ->reached Qz1e.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
account_snapshot u t bs tx.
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
exact(snapshot_same_memory u t bs tx (f_equal fst Early) Domain Byte).
- assert(Pre:P caller).
{ refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(scan_mark_layout x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered) Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).
pose proof(clear_scan_snapshot u caller bs pl rows n bo arr tx log builder msg fence first
Map Init Order Key KeyGap After At)as Scan.
refine(account_snapshot_frame u last t bs tx Exit _).
refine(account_snapshot_trans u z last bs tx (account_snapshot_frame u caller z bs tx Entry Scan) _).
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
exact(directory_journal_snapshot z last bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L tab addr value
(path_mapped _ _ _ _ M Path) Rz Before After Slot T K Eval).
Qed.
End Loss.
End Qz314d.

Module Qz314e.
Import Qz30f2 Qz1c2f Qzf0d Qz8c5 Qz4f.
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
Import Qzd65 Qz22d7 Qz8b7 Qzd4 Qz3 Qz1 Qz184e Qz4a Qzd52 Qz18 Qz2ac Qz81 Qz30ca Qz30d3 Qz30c9 Qz1c36 Qzdd3 Qze99 Qze97 Qz5 Qz670 Qz1e Qz8f2 Qz6a5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem account_journal_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(returning_jset_writer_frame (function_body guestFn_jset) s s t hp log tab key value ret M H Lim Fit J Cap T K V
(reached_root _ _) Run)as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:runtime_tables_owning en bs tx msg fence first owns).
{ refine(reserved_tables_across_journal s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:gas_cell en tx 16=Word tab).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
refine(account_snapshot_trans s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(account_snapshot_frame en fin t bs tx Ft _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 16 20 24 32) tab rv Pen ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ M AtE) Te _).
left;exists key,value;auto.
Qed.
End Qz314e.

Module Qz314f.
Import Qz1e66 Qz314b Qz314e Qz30c9.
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

Theorem commit_journal_snapshot (start en t:S) floor kbuf address lo L ws item kb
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
account_snapshot u v bs tx /\Rows v /\Cache v) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->(separated_block_account_key bs ca \/reserved_address_key en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
account_snapshot en t bs tx /\Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>account_snapshot en st bs tx /\R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
(separated_block_account_key bs ca \/reserved_address_key st bs tx msg fence first ca) /\Rows st /\Cache st).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Snap & Tables & Indexes & Ordered & Linked & Read & Ru & Cu);split.
{ exact(account_snapshot_trans en u v bs tx Snap(snapshot_same_memory u v bs tx (f_equal fst Data) Dom Byte)). }
split.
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
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Snap & Tables & Indexes & Ordered & Linked & Read & Ru & Cu).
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
split.
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx Code Visit Ts)as(tab & k & val & _ & Slot & T & Arg & V).
exact(account_snapshot_trans en u v bs tx Snap
(account_journal_snapshot u v bs pl rows n bo arr tx log builder msg fence first tab k val value
(path_mapped _ _ _ _ Map Visit) Tables Before After J C Slot T Arg V Eval)). }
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
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)as(Step & Layout).
split;[exact(account_snapshot_trans en u v bs tx Snap Step)|].
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj (account_snapshot_start en bs tx)(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0))))))))as(Sn & _ & _ & _ & _ & _ & Result).
exact(conj Sn Result).
Qed.
End Qz314f.

Module Qz3150.
Import Qz2629 Qz314d Qz314f Qz30c9.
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



Theorem commit_layout_snapshot start u t ret ca L ws item kb:
mapped start ->reached Qz1e.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->(separated_block_account_key bs ca \/reserved_address_key u bs tx msg fence first ca) ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
account_snapshot u t bs tx /\Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After (RM & Index & Floor & All) Key Ru Cu Arg Read Run.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(commit_journal_snapshot start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia) Base Span Gap Ru Cu _ (path_mapped _ _ _ _ M Visit) RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
split.
- exact(clear_account_snapshot bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval).
- exact(clear_layout_local bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval).
Qed.

End Loss.
End Qz3150.

Module Qz3151.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import Qz3 Qz17c Qz32a Qz6ad Qze2e Qz2253 Qz1d56 Qz876 Qz927 Qz8e9 Qze1 Qz81 Qze3 Qz8e8 Qz5 Qz1e Qzab6.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Theorem move_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_move_ether) sys ->
reached (function_body guestFn_move_ether) sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Safe).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe move_initialized Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
End Qz3151.

Module Qz3152.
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
Import Qz233a.
Theorem reserved_account_frames input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot getter s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->reserved_address_key s bs tx msg fence first ca ->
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
destruct(reserved_address_key_reads en bs tx msg fence first ca (reserved_address_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(Own X V)) Key)
(proj1(proj2 L)))as(Tx & Bl).
destruct(resident_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia) L Floor (Ad ca Addr) Tx Bl Opt)as(New & Words).
split;[exact New|split].
+ exact(relocation_trans s en last bs tx msg fence first Own (resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L))).
+ exact(record_frame_trans s en last tx msg Msg (proj2(resident_record_frame input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L)))).
Qed.
End Qz3152.

Module Qz3153.
Import Qz30d7 Qz3150 Qz314b Qz30cb Qz30c9 Qze97.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qz1c5b Qz2629 Qz262a Qz261c Qz2453 Qz23b0 Qz20f7 Qz225e Qz220e Qz182f Qz26b4 Qz262b Qz262d Qz225b Qz2151 Qz8b7 Qz3 Qz1eb6 Qz1 Qz150a Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz12bc Qz18 Qz186f Qzdf7 Qze89 Qz185f Qz185e Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qz11c8 Qz30de Qz30d0 Qz3151 Qz203d Qze3 Qz5 Qz12ab Qz1e Qz233a Qz3152 Qz8f2 Qz6ac Qz159 Qz173 Qz1e69 Qz1eb8 Qz1ec3.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem transfer_placed_snapshot input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->
witness_cache_after_workspaces start ws ->journal_cache_gap log L item ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
Step fin /\account_snapshot en fin bs tx.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x /\account_snapshot en x bs tx) /\ R x /\ preserves_reservations en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
refine(proj1 (_:P fin)).
apply(transfer_heap_keys en fin P value M (conj (conj Initial(account_snapshot_start en bs tx))(conj Live (fun X V=>V))));[| | | | |exact Whole].
- intros x y Same Domain Byte ((Old & Snap) & Tables & Word);split.
{ split;[|exact(account_snapshot_trans en x y bs tx Snap(snapshot_same_memory x y bs tx (f_equal fst Same) Domain Byte))].
apply(destruction_move bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ intros X V;exact(proj1(proj2(transfer_data x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x (_ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Old & Snap) & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
{ destruct Old as(Rows & Place & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(account_snapshot_trans en x y bs tx Snap
(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first _ Tables (fun _ _ W=>W) Dom Byte _)).
intros h a Hh _ End _ _;unfold heap_ptr_at in Ptr,Hh;rewrite Ptr in Hh;injection Hh as <-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte (fun a _=>Below a) Upper)
Sponge (proj1 Work) Before After Rows Cache)as(Ry & Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_ & _ & _ & h & _ & _ & _ & (H & _ & _ & BT & TF & FM & MF & FH & _) & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At ((Old & Snap) & Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/reserved_address_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(reserved_address_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(reserved_address_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\preserves_reservations z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ intros X V;exact(proj1(getter_relocation input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(reserved_account_frames input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Rel & _).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows & Cache).
pose proof Tz as(Rm & Ix & _).
assert(Mode:account_key_phase true z tx key /\account_block_key z bs key \/
table_resident_key_at z tx 8 20 key /\table_resident_key_at z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:lookup_key z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Qz262b.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key (conj Rm Ix) Small)|now left]. }
left;exact(key_facts_of_lookup z bs tx key Ix Look).
- right;exact(reserved_address_key_reads z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(account_snapshot_trans en z y bs tx (account_snapshot_frame en x z bs tx eq_refl Snap)
(get_account_snapshot_mode input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(root_getter_rows_placed input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb
D (fun p u=>move_nibble_origin input ctxt initial k en p u D Root) Map Root Seen Releases Saved (conj Cache Rows) Before After Sponge Work Mode Addr Run Time)as(Cy & Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen ((Old & Snap) & Ready & Word) Run.
pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,has_word u(strlit "addr")key /\(separated_block_account_key bs key \/reserved_address_key u bs tx msg fence first key)).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(reserved_address_key_keep en u _ _ _ _ _ _ (fun X V=>Word X V) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(reserved_address_key_keep en u _ _ _ _ _ _ (fun X V=>Word X V) K0)]. }
destruct Addr as(key & A & Read).
pose proof Old as(Rows & Placed & Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:separated_account_commit_key tx key \/reserved_address_key u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm & Ix & Floors & Links).
destruct(transfer_early_commit_reserved u last bs pl rows n bo arr tx log builder msg fence first rv key
(path_mapped _ _ _ _ M Seen) Rm Ix Floors Links Order K Before After J C A ReadTx Run)
as(Post & Idx & Order2 & Links2 & Pass & _ & Early).
split.
{ destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(commit_layout_snapshot bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span Gap Order High After (conj Rm(conj Ix(conj Floors Links))) K Rows Cache A Read Run)as(Scommit & Rend & Cend).
split;[|exact(account_snapshot_trans en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(cache_placed_slab u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj (conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))).
Qed.

Theorem transfer_placed input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->
witness_cache_after_workspaces start ws ->journal_cache_gap log L item ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
Step fin.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
exact(proj1(transfer_placed_snapshot input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient D Root Work Gap High Initial Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap)).
Qed.
End Qz3153.

Module Qz3154.
Import Qz30c9.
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
Import Qz1e51 Qz1cfc Qz261c Qz24c5 Qz2253 Qz24cb Qz22eb Qz182f Qz105f Qz10d5 Qzd54 Qz8b7 Qz3 Qz17c Qz1 Qz450 Qz44f Qz1a9 Qz32a Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz18 Qzdf7 Qz2ac Qz5d5 Qz8eb Qze1 Qz1d56 Qz81 Qz11c8 Qz55 Qz30de Qz3147 Qz3153 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2 Qz6ac.
Import Qz261d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_placed_local input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz1e.entry_call start main sys ->reached main sys move en ->
witness_cache_after_workspaces start ws ->journal_cache_gap log items item ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->Step t /\account_snapshot en t bs tx.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old.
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
exact(transfer_placed_snapshot input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient (readable_reserved _ _ _ _ _ _ _ SR) (or_introl RR) Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem destruction_transfer input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
witness_cache_after_workspaces boot ws ->journal_cache_gap log items item ->
reached Qz1e.entry_call boot main s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruction_leaf s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower (strlit "move_ether").
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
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
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(FromY:Step z /\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(account_snapshot_trans x y z bs tx
(account_snapshot_frame x x y bs tx eq_refl(account_snapshot_start x bs tx))(proj2 FromY))). }
exact(move_placed_local input ctxt initial k s ws item items address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Work Gap U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End Qz3154.

Module Qz3155.
Import Qz3140 Qz30c9.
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
Import Qz1cfc Qz1c09 Qz261c Qz22eb Qz1f47 Qz8b7 Qzf0c Qz189f Qz1f4a Qz1a9 Qz3d1 Qz127b Qz23 Qzd52 Qz24e7 Qz24f3 Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz11c8 Qz3148 Qz314a Qz30de Qz3154 Qz3147 Qz1981 Qz5 Qz670 Qz12ab Qzc08 Qz1e Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem destruction_all_at input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
witness_cache_after_workspaces start ws ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall q,List.In q inner ->apart_from(fun b len=>packet_allocations s ev b len \/cache_regions ws item b len)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
tracked_writers s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner frame_dispatch_call s lower.
Proof.
intros builder D start U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _) Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links))) Handles))). }
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c size [(-> & ->)|(q & I & Seg)] Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
assert(SepRows:forall q,List.In q inner ->apart_from(packet_allocations s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size (or_introl A)). }
refine(destruction_cases s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner
input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(destruction_transfer input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(destruction_emit input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(destruction_deletion input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.

Theorem destruction_all input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
witness_cache_after_workspaces start ws ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall q,List.In q inner ->apart_from(fun b len=>packet_allocations s ev b len \/cache_regions ws item b len)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
tracked_writers s bs pl rows n bo arr tx log buf address msg fence first (w2n tx) kb ws item inner frame_dispatch_call s lower.
Proof.
exact(destruction_all_at input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner (w2n tx)).
Qed.
End Qz3155.

Module Qz3156.
Import Qz3140 Qz30c9.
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
Import Qz21bc Qz1c09 Qz218c Qz22eb Qz1f47 Qz8b7 Qzf0c Qz1d10 Qz1899 Qz189f Qz184e Qz1a9 Qz3d1 Qz127b Qz23 Qzd52 Qz24e7 Qz24f3 Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz22f1 Qz30de Qz2fbd Qz3141 Qz2489 Qz248c Qz2488 Qz3068 Qz306a Qz308e Qz1981 Qz5 Qz670 Qzc08 Qz1e Qz159.
Import Qz3155 Qz1b51 Qz1c13 Qz1f4a.
Import Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem destruct_storage_head input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->receipt_order s ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
preserves_regions s t bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
rj_inv s ev rec tail l bs tx msg fence first t /\
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t.
Proof.
intros D start builder frames U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order Stack Owner Move Head.
destruct(destruct_packet_site input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order)as(H & R).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Head) Key)
as(_ & ws & old & _ & Work & _ & _ & _ & Cache & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
split;[exact R|].
refine(destruct_storage_exit s t ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb
Chain Nest X Ptr Stack Owner Order Move H R _ _).
- refine(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first frames ws old kb Head _ C ltac:(lia) Cache).
destruct Owner as(owns & Rt & Full).
exists owns;split;[exact Rt|].
intros p r I b len Item;exact(conj(Full ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros item address inner Place Rows Sep High.
assert(Writers:tracked_writers s bs pl rows n bo arr tx log buf address msg fence first (w2n tx) kb ws item inner frame_dispatch_call s lower).
{ refine(destruction_all input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Work _ _ _).
- exact(proj1(proj2 Head) ws item (proj1(proj2 Place))).
- intros q I d size b len [A|A] Seg.
+ apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact A]|exact Seg].
+ exact(Sep q I d size b len (or_intror A) Seg).
- intros b len A;apply(High b len);exists ev,rec;split;[now left|exact A]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first (w2n tx) kb ws item inner Before After
frame_dispatch_call s t lower ev rec Ms (proj1(proj1 X)) (reached_root _ _) Fetch Fr Gap (executing_stack_floor s ev rec (proj1 X))
ltac:(rewrite Run;exact Time) (conj Rows Place) Writers Run)as((Nxt & Post) & _).
exact(conj Post Nxt).
Qed.
End Qz3156.

Module Qz3157.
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
Import Qz21b0 Qz3d1 Qz8b1 Qz1bef Qz2ef3 Qz1374 Qz136c Qz1b65 Qz188c Qz54 Qz3038 Qz2489 Qz306b Qz3068 Qz306a Qz308e Qz5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A successful launch adds a child with scratch-only storage. Rejection
   leaves the same chain. Both paths keep the parent packet headers. *)

(* A newly opened child has no heap packet yet. Thus a single separation
   proof for the caller's packets suffices on both the launch and local paths. *)
Theorem launch_storage_exit (start s t y:S) lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb:
state_frame y=state_frame t ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->receipt_order s ->
(qbb s ev rec t \/child_publication start s s t ev rec tail lower) ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~active_child t ev ->~packet_loss_shape t) ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s ((ev,rec)::tail)) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros End Chain Nest Pack Order Route Cells Fresh Bundle.
pose proof(proj2(launch_packet_carry start s t lower ev rec tail root stack _
Chain Nest Pack Order (chain_regions_seed s ev rec tail Chain) Route Cells Fresh))as Back.
intros e r rest (E & R & Ch).
assert(Ct:current_chain t e r rest).
{ rewrite (f_equal(@globals 64 _)End:globals y=globals t)in E,R.
exact(conj E(conj R(spill_chain_memory y t e r _ (eq_sym(f_equal(@memory 64 _)End)) Ch))). }
apply(storage_head_eq bs pl rows n bo arr tx log buf msg fence first t y _ End).
exact(store_bundle_exit t bs pl rows n bo arr tx log buf msg fence first _ ws kb _ Bundle (Back e r rest Ct)).
Qed.
End Qz3157.

Module Qz3158.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f01 Qz208f Qz182f Qz1f4d Qz8b7 Qz1d10 Qz189f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz127b Qz23 Qz1bef Qz2ef3 Qzf46 Qzf Qz18 Qz1374 Qz46f Qz2ac Qz1b65 Qz10 Qz15af Qz81 Qz54 Qz22f1 Qz2ffe Qz2ffd Qz3037 Qz3157 Qz24bc Qz2489 Qz248c Qz3029 Qz3028 Qz3036 Qz306b Qz3068 Qz306a Qz308e Qz1981 Qz5 Qz1e Qzc Qz63.
Import Qz30b8 Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Keep the handler's universal quantifier over storage pins. A caller
   can replay the same proof at its own floor and outer table address. *)
Definition launch_preserves_pins (a u:S) bs pl rows n bo arr tx log buf msg fence first:=
exists ws kb X,store_bundle a bs pl rows n bo arr tx log buf msg fence first ws kb X /\
forall tag,pinned_bundle tag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle tag u bs pl rows n bo arr tx log buf msg fence first ws kb X.

Theorem launch_storage_witness input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live Aux:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
packet_launch_route start head lower ->packet_quiet_handler start head lower bs tx msg fence first Live ->
packet_paid_handler start head lower bs tx msg fence first Live Aux ->
packet_create_handler start head lower bs tx msg fence first Live Aux ->
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->Aux x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->List.In(w2n op)launch_bytes ->guest_arenas a ->
w2n bs<=w2n log ->
(forall root stack ev rec tail l ws kb,
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(qbb a ev rec u \/child_publication start a a u ev rec tail lower) ->
launch_handler_fields a u ev rec tail ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
forall stamp,pinned_bundle stamp a bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions a ((ev,rec)::tail)) ->
pinned_bundle stamp u bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions a ((ev,rec)::tail))) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y /\
launch_preserves_pins a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Launch Quiet Paid Create x y j Past On Run Next Time Lx Evidence Bank W
(Full & Floor & Own & Order & Store) pc u op a Pc Site Fetch Call NC EndFull No I Byte Arena Before Action.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 Exec)as(E & Cur & _).
assert(C:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(xinv_data x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ca:current_chain a ev rec tail)by exact(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))).
assert(Chain:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns & Rt & Ch).
exists owns;exact(conj(preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt)Ch). }
assert(Handlers:launch_handler_sites (w2n op) frame_dispatch_call a a ev rec tail).
{
destruct((N.eqb (w2n op) 244 || N.eqb (w2n op) 250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
Arena ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb (w2n op) 241 || N.eqb (w2n op) 242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn [launch_bytes List.In] in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(owned_launch_fields (w2n op) frame_dispatch_call a a u ev rec tail l bs tx msg fence first
Ca Xa (packet_owner_frame x a bs tx msg fence first eq_refl Own) Byte (reached_root _ _) Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Handlers Call)as(Sites & Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
Arena ev rec tail root stack C Exec Nest Buf)as(By & Route).
pose proof(publication_fresh start a u ev rec tail lower
(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ M Site)) Route)as Fresh.
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hb).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl (Store ev rec tail C))as Entry.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Entry) Key)
as(_ & ws & old & _ & _ & _ & _ & _ & Cache & _).
assert(End:state_frame y=state_frame u)by(rewrite EndFull;reflexivity).
enough(Init:store_bundle a bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions a ((ev,rec)::tail))).
{ destruct(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions a ((ev,rec)::tail))
a u Init (Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route (conj Sites Cells) Key))as(Post & Motion).
refine(conj _(conj (cache_motion_frame x a u y eq_refl End Motion) _)).
2:{ exists ws,kb,(chain_regions a ((ev,rec)::tail)).
exact(conj Init (Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route (conj Sites Cells) Key)). }
exact(launch_storage_exit start a u y lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb
End Ca Nest (proj1(proj2 Xa)) (receipt_order_frame x a eq_refl Order) Route Cells Fresh Post). }
refine(store_bundle_entry a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain Before Cache).
destruct(packet_owner_frame x a bs tx msg fence first eq_refl Own)as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(packet_stack_frame x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
Qed.
End Qz3158.

Module Qz3159.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2902 Qz1f3c Qz251e Qz2e9 Qz1b56 Qz3 Qz189f Qz1a9 Qzfc Qz480 Qz477 Qze0 Qz186f Qz1374 Qz2c Qz2f2c Qz5d5 Qz81 Qz54 Qz55 Qz3000 Qz2fff Qz71b Qz1377 Qze3 Qz5 Qz670 Qz1e Qz86c Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma paid_packet_from_cells input ctxt s0 k lower (a u:S) op ev rec root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
guest_arenas a ->
(forall e pre,reached frame_dispatch_call a(function_body(opcode_decl op))e ->state_frame e=state_frame a ->
evaluate(before_mark funds_mark(function_body(opcode_decl op)),e)=(None,pre) ->parent_push_fits pre ev) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
Qz2f2c.paid_ready h (opcode_decl op)) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre rr,evaluate(before_mark funds_mark(function_body(opcode_decl op)),h)=(rr,pre) ->launch_flow rr ->
quiet_cells a pre ev) ->
(forall h y r,reached frame_dispatch_call a (function_body(opcode_decl op)) h ->state_frame h=state_frame a ->
evaluate((function_body(opcode_decl op)),h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,relocated_segment a p b len ->
forall x,contained_word b len x ->memory y x=memory a x) ->
quiet_packet_fields op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X (hp & fp & sp & (Hp & _) & _ & Hi & _) Room Ready Prefix Heap h y r At Eq Eval Flow.
assert(Kind:opcode_decl op=guestFn_op_callcode \/opcode_decl op=guestFn_op_call)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Eval)as Le.
assert(Rows:forall target v en,caller_path funds_mark target v (function_body(opcode_decl op)) h ->
reached(function_body(opcode_decl op))h begin_generic en ->memory_globals en=memory_globals v ->
paid_addresses v en ->readable_launch_rows en).
{ intros target v en Path Hit Same Addr.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
exact(handler_readable_launch_rows _ _ h pre v en Exec Hit Data (eq_trans Same(eq_sym Data)) Addr
(Ready h At Eq pre v target Exec Path Data)). }
destruct(frozen_paid input ctxt s0 k lower a h y (opcode_decl op) r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P
(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) (proj1 (or_comm _ _) Kind) Nest X Hp Hi
(fun pre rr E L=>quiet_cells_only a pre ev(Prefix h At Eq pre rr E L))
Rows (fun pre E=>Room h pre At Eq E) Eval Flow)
as((Place & _) & Frozen & _).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End Qz3159.

Module Qz315a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz22eb Qz28f7 Qz2240 Qz1b56 Qzf0c Qz3 Qz1197 Qz188a Qz1a9 Qzde Qz8b1 Qz480 Qz127b Qz1c19 Qz1bec Qz24f3 Qz1bee Qz18 Qz2ac Qz2e77 Qz2f29 Qz2e9c Qz2f2b Qz2e9e Qz2eb2 Qz2f2a Qz2e7e Qz5d5 Qz81 Qz54 Qz55 Qz71b Qze3 Qze97 Qz5 Qz1e Qz12c1 Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_paid_fit input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
evaluate(funds_setup op,e)=(None,pre) ->parent_push_fits pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec.
assert(Data:memory_globals e=memory_globals a)by exact(f_equal (@memory_globals HostMemory.HostMemory)Fe).
pose proof(executing_stack_data a e ev rec Data Ex)as Se.
pose proof(buffer_data_transfer a e ev Data Pb)as Be.
assert(Ae:guest_arenas e)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:rjbL e ev rec e)by exact(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)).
pose proof(evaluate_decls_functions _ guestAst s0 D)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Root.
assert(Kind:exists bnd,(opcode_decl op=guestFn_op_call /\bnd=call_bnd) \/ (opcode_decl op=guestFn_op_callcode /\bnd=cc_bnd)).
{ destruct Op as[->| ->];[exists call_bnd;left|exists cc_bnd;right];split;reflexivity. }
destruct Kind as(bnd & Kind).
refine(proj2(paid_light_room e pre ev rec _ bnd Kind Me Fr Gap _ Ie Exec)).
intros site f args B Wm Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At (Ix & Fits) Enter Run Fl.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(light_extend start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap Ix Enter Run Fl)|].
exact(fits_extend start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix)) Enter Run Fl Fits). }
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_room_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_room_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(runtime_readable_sender op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|Al]].
- exact(paid_handler_room input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst f;destruct Op as[->| ->].
+ exact(paid_alive_room input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
+ destruct Kind as[(Bad & _)|(_ & ->)];[discriminate Bad|discriminate B].
Qed.
End Qz315a.

Module Qz315b.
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
Import Qz1c5b Qz4f5 Qz2a49 Qz2a50 Qz2a43 Qz1862 Qz21c0 Qz3 Qz1 Qz44f Qz23 Qz12bc Qz18 Qz2ac Qz5d5 Qz81 Qz5 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem receipt_alive_packet sel input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->packet_reservations en z bs tx msg fence first sel.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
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
assert(At:reached Qz1e.entry_call start(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof(proj2(launch_optional sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B (N.le_trans _ _ _ Time Ck) Sponge target (or_introl(conj Kp Kb)) eq_refl (proj1 I)))as Keep.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(packet_after_frame en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(packet_reservations_trans en y last _ _ _ _ _ sel (packet_reservations_trans en x y _ _ _ _ _ sel (packet_reservations_frame en x _ _ _ _ _ sel eq_refl) Keep) (refund_reservations y last _ _ _ _ _ sel (refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Qz315b.

Module Qz315c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz223b Qz2a47 Qz1f3b Qz1862 Qz22eb Qz2240 Qz1b56 Qzf0c Qzd4 Qz3 Qz1 Qze05 Qz188a Qz44f Qz1a9 Qzde Qz8b1 Qz480 Qz127b Qz12bc Qz473 Qz24f3 Qz1f22 Qz12de Qz18 Qz2ac Qz2e77 Qz2eb2 Qz2e7e Qz5d5 Qz31e Qz81 Qz54 Qz2f8d Qz2f53 Qz203d Qze3 Qze97 Qz5 Qz1e Qz173 Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_lookup_packet sel input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(receipt_query x bs tx key \/ lookup_key x bs tx key) ->has_word(set_locals ls(dec_clock x))(strlit "addr")key ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
refine(packet_reservations_trans x en z _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ sel eq_refl) _).
destruct Query as[Query|K].
2:{ destruct(key_facts_of_lookup en bs tx key (proj2(proj2 Ien))
(lookup_key_data x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx & Bl).
exact(launch_account_packet sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz (proj1 Ien) Floor key Tx Bl Arg). }
assert(Q:receipt_query en bs tx key).
{ destruct Query as[Low|(Tx & Bl)];[now left|right].
exact(conj(table_resident_key_frame x en _ _ _ _ eq_refl Tx)(table_resident_key_frame x en _ _ _ _ eq_refl Bl)). }
exact(receipt_getter_packet sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.

Lemma sender_lookup_packet sel input ctxt s0 k lower op (h x z:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(sender_lookup_address op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
exact(receipt_lookup_packet sel input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz (path_mapped _ _ _ _ M At) Entry Run Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Arg).
Qed.

Lemma paid_sender_site_packet sel input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
refine(sender_lookup_packet sel input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz Run Fl (proj1 Lay) Op Me Fr _ At Yes Here En Ix _).
- unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)).
Qed.
End Qz315c.

Module Qz315d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz1862 Qz2240 Qz1b56 Qzf0c Qz3 Qzf6f Qz1 Qz2e76 Qz188a Qz1a9 Qzde Qz12fd Qz480 Qz473 Qz24f3 Qz1f22 Qz18 Qz2ac Qz2e9d Qz2e99 Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz315c Qze3 Qz5 Qz1e Qz173 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_nested_packet sel input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
calls_here site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(funds_setup op)e site v ->
Qz81.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->finish_or_error res ->
packet_reservations v fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(cut_invocation_anchor a u e v fin funds_mark _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:nested_getter site=true).
{ unfold nested_getter;rewrite No;destruct site;cbn[calls_here]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(getter_origin _ _ _ _ (proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fc Look)as Eq;subst site.

assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0 (strlit "ext_code_of") av (function_body guestFn_ext_code_of) ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx (or_introl eq_refl) Here Enter)
as(key & _ & _ & Ien & Addr & Target).
set(en:=set_locals ls(dec_clock x))in *.
refine(receipt_lookup_packet sel input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved (reached_trans _ _ _ _ _ _ Site Rp) Lz Mv Entry Run Fl Floor Ien (or_intror Target) _).
destruct Here0 as(_ & <-).
destruct Entry as(vals & Av & L & _).
change(extra.OPT_MMAP (eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _;reflexivity|discriminate L].
Qed.
End Qz315d.

Module Qz315e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz223b Qz1862 Qz22eb Qz2240 Qz1b56 Qzf0c Qz3 Qzf6f Qz1197 Qze05 Qz2e76 Qz188a Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz480 Qz127b Qz473 Qz24eb Qz24f3 Qz1bee Qz1f22 Qz18 Qz186f Qz872 Qz2ac Qz2ea0 Qz2e77 Qz5d5 Qze1 Qz31e Qz81 Qz54 Qz55 Qz315b Qz315d Qz315c Qze3 Qze97 Qz5 Qz1e Qz173 Qz207b Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_alive_packet sel input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
packet_reservations x fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(cut_invocation_anchor a u e x fin funds_mark _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
exact(packet_reservations_trans x inner fin _ _ _ _ _ sel (packet_reservations_frame x inner _ _ _ _ _ sel eq_refl)
(receipt_alive_packet sel input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Lz Floor Ien Arg Range Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.

Lemma paid_account_packets sel input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->
calls_here site f args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(handler_setup_writer f W Ne Nw);contradiction.
- intros x p ls rt r z At En Run Fl.
destruct(sender_site site)eqn:Yes.
+ exact(paid_sender_site_packet sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+ exact(paid_nested_packet sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(paid_alive_packet sel input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Qz315e.

Module Qz315f.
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

Import Qz223b Qz1862 Qz1b56 Qzf0c Qz3 Qzf6f Qz1197 Qz2e76 Qz188a Qz1a9 Qzde Qz2c8 Qz12fd Qzfc Qz480 Qz473 Qz24f3 Qz1bee Qz18 Qz186f Qz872 Qz2e99 Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz3031 Qze3 Qz5 Qz1e Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma paid_handler_read_packet sel input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
forall x p ls rt r z,reached(before_mark funds_mark(function_body f0))e site x ->rjbL x ev rec x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0.
refine(read_packet_anch sel input ctxt s0 k lower a u e x0 ev rec funds_mark _ site f args bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz315f.

Module Qz3160.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2386 Qz223b Qz2385 Qz2a4a Qz1862 Qz235c Qz2238 Qz2073 Qzf0c Qz3 Qzf6f Qzf94 Qz2e76 Qz188a Qz1a9 Qzde Qz12fd Qz480 Qz473 Qz1f22 Qz18 Qzf8b Qz2071 Qz2ac Qz2e9b Qz1c63 Qz31e Qz81 Qz54 Qz3032 Qze3 Qze97 Qz5 Qzf73 Qz173 Qz207b Qz2070 Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem paid_warm_packet sel (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->opcode_decl op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
inner_read_setup (funds_setup op)e P ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
packet_reservations x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(setup_at_entry s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(funds_scan op Op)as(Cut & Only & Scan & _).
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Scan).
assert(Code:inner_read_setup (funds_rest op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh (reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(paid_warm_cost op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(paid_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(wcall_here _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:setup_key (set_locals ls(dec_clock x)) ev).
{ destruct(wmark(masked_operand_name op)site)eqn:Mk.
- apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
apply(setup_masked_key x ev ls Fe (proj1 Px));exact(warm_actual_operand x _ _ p ls rt (path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(funds_other_warm op e x site args Op M At Here Mk)as(-> & ->).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e x delegated_warm (proj1 M) At eq_refl)as(mid & Price & Tail).
destruct(paid_price_reached op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm & _) & _).
destruct(priced_relative (paid_tail op) _ e mid x (masked_operand_name op) ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(paid_route op Op))) ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad) M Fe Fe (or_introl eq_refl)Cb Price Pm Tail)as(key & Word & Rel).
exists key;split;[|exact Rel];exact(warm_actual_operand x _ key p ls rt (path_mapped _ _ _ _ Mz Rs)Word Enter). }

destruct Word as(addr & Addr & Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in *.
exact(packet_reservations_trans x en t _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ sel eq_refl)
(launch_warm_packet sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx
(message_setup_same x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End Qz3160.

Module Qz3161.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz2377 Qz21bf Qz223b Qz2227 Qz2a46 Qz2a43 Qz235a Qz1862 Qz22eb Qz21c0 Qz21c1 Qz1b56 Qzf0c Qz3 Qz1197 Qz318 Qz188a Qz1a9 Qzde Qz2c8 Qz12fd Qz480 Qz127b Qz1aff Qz477 Qz24f3 Qz1bee Qz18 Qz872 Qz2ac Qz2e77 Qz2ea6 Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz315e Qz315f Qz3160 Qz2f67 Qz3004 Qze3 Qze97 Qz5 Qz1e Qz12c1 Qz207b Qz1345 Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_setup_reservations sel input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall pre r,evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
packet_reservations a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:state_frame e=state_frame a)by exact Fe.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>packet_reservations a y bs tx msg fence first sel).
assert(MG:memory_globals e=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas e).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qz21bc.preserves_regions a y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site a ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
set(q:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qz68.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(packet_reservations_trans a x z _ _ _ _ _ sel Lx
(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0)))). }
refine(proj2(proj1(funds_prefix_watch a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & Lx) & B & A) Enter Eval Good.
assert(Keep:scratch_watch a ev rec q z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ SiteE At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(expand_scratch_watch start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(packet_reservations_trans a x z _ _ _ _ _ sel Lx (launch_expand_packet sel start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good)).
- assert(Wm:member_name setup_writers name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+ destruct(paid_target_writers x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
(or_introl(conj eq_refl eq_refl)) x p ls rt out z At (conj Ix eq_refl) Enter Eval Good)as(((Sz & _) & Bz & Az) & Slot).
destruct(creation_site z ev rec 112 Fr Gap Sz eq_refl)as(_ & _ & _ & _ & _ & Apart & _).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+ refine(packet_reservations_trans a x z _ _ _ _ _ sel Lx _).
destruct(classic(name=strlit "warm_address"))as[->|Nw].
* destruct Lay as(_ & _ & Ix0 & Handles).
refine(paid_warm_packet sel a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me Fe Fr Ex Arena RM Links W1 W2 _ Cb site x args p ls rt At Here Enter out z Eval Good).
exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix0)Links W1 W2)
(conj Ix0 Handles))).
* destruct Wm as[Wr|Other].
-- exact(paid_handler_read_packet sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wr Ne Nw Here x p ls rt out z At Ix Enter Eval Good).
-- refine(paid_account_packets sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args (or_intror Other) Ne Nw _ _ Here x p ls rt out z At Enter Eval Good);
destruct Other as[->|[_ ->]];intro Bad;discriminate Bad. }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(packet_reservations_frame a e _ _ _ _ _ sel Eq))
(conj(buffer_data_transfer a e ev MG Pb)Ah)).
Qed.
End Qz3161.

Module Qz3162.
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

Import HostMemory.
Import Qz223b Qz1f3c Qz251e Qz22eb Qz1b56 Qzf0c Qzd4 Qz3 Qz188a Qz1a9 Qzde Qz480 Qz127b Qz473 Qz24f3 Qz1bee Qze0 Qz18 Qz2c Qz2f2c Qz5d5 Qz81 Qz54 Qz55 Qz3161 Qz2f7c Qz2f67 Qz2f3b Qz1981 Qz1377 Qze97 Qz5 Qz670 Qz1e Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma paid_heap_packet input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
paid_ready e (opcode_decl op) ->
evaluate(function_body(opcode_decl op),e)=(r,t) ->finish_or_error r ->
(forall en mid,reached(function_body(opcode_decl op))e(function_body guestFn_generic_call)en ->
rjbL e ev rec en ->readable_launch_rows en ->
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(funds_setup op,e)=(None,pre) ->
caller_path funds_mark tgt v(function_body(opcode_decl op))e ->
memory_globals pre=memory_globals v ->memory_globals en=memory_globals v ->paid_addresses v en ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,relocated_segment a ptr b len ->
forall q,contained_word b len q ->memory mid q=memory en q) ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,relocated_segment a ptr b len ->
forall q,contained_word b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ (owns & R & Chain) Ready Run Flow Success ptr z InP b len Seg q InQ.
destruct(Chain ptr z InP b len Seg)as(Own & Floor).
pose proof R as(hp & _ & _ & _ & Hp & _ & Lim & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo & Hi).
assert(Loc:launch_location ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Mem:memory e=memory a)by exact(f_equal (@memory _ _) Fe).
enough(Keep:gas_cell t q 0=gas_cell e q 0).
{ unfold gas_cell in Keep;rewrite(proj1 WORD_ADD_0),Mem in Keep;exact Keep. }
refine(proj1(paid_op_pointer_at q 0 e t ev rec op r Op Me Fr Gap Loc _ Ready Run Flow _)).
- intros pre rr Pre Good.
split;[exact(proj1(paid_setup_pointer input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold gas_cell;rewrite(proj1 WORD_ADD_0),Mem.
exact(proj2(paid_setup_reservations (fun _ _=>True) input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre rr Pre Good owns R)
b len q Own Logic.I Floor InQ).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
exact(Success en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ).
Qed.
End Qz3162.

Module Qz3163.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.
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

Import HostMemory.
Import Qz223b Qz1f3c Qz251e Qz22eb Qz1b56 Qzf0c Qzd4 Qz3 Qz188a Qz1a9 Qzde Qz480 Qz127b Qz473 Qz24f3 Qz1bee Qze0 Qz18 Qz2c Qz2f2c Qz5d5 Qz81 Qz54 Qz55 Qz3161 Qz2f7c Qz2f67 Qz2f3b Qz1981 Qz1377 Qze97 Qz5 Qz670 Qz1e Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma paid_heap_from_tables input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
sourceBase<=w2n bs ->
(forall pre v tgt,evaluate(funds_setup op,e)=(None,pre) ->
caller_path funds_mark tgt v(function_body(opcode_decl op))e ->memory_globals pre=memory_globals v ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\readable_current_key e pre ev bs tx msg fence first) ->
evaluate(function_body(opcode_decl op),e)=(r,t) ->finish_or_error r ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,relocated_segment a ptr b len ->
forall q,contained_word b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Base Carry Run Flow.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
refine(paid_heap_packet input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain _ Run Flow _).
- intros pre v tgt Pre Path Data.
destruct(Carry pre v tgt Pre Path Data)as(Tables & Journal & Key).
exact(readable_input_rows e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ.
destruct(Carry pre v tgt Pre Path E1)as(Tables & Journal & Key).
pose proof(paid_keys_from_path e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(reached_trans _ _ _ _ _ _ Rl Hit)as At.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Call))as Time.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men (proj2(proj2 Bank))
Fr Gap (proj1(proj1 Bank))(or_intror Rows) U P Time Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp & _ & Bp & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
destruct Chain as(owns & R & Ch).
destruct(Ch ptr z InP b len Seg)as(Own & Floor).
pose proof(proj1(paid_setup_reservations (fun _ _=>True) input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
rewrite(f_equal fst Same:memory en=memory pre).
refine(proj2(launch_paid_packet pre bs pl rows n bo arr tx log builder msg fence first (fun _ _=>True) input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Dt Bt owns Rp)b len q Own Logic.I Floor InQ).
unfold begin_generic;rewrite Call;exact Time.
Qed.
End Qz3163.

Module Qz3164.
Import Qz3163 Qz2f69 Qz1061 Qz1623 Qz44f.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.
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

Import HostMemory.
Import Qz223b Qz1f3c Qz251e Qz22eb Qz1b56 Qzf0c Qzd4 Qz3 Qz188a Qz1a9 Qzde Qz480 Qz127b Qz473 Qz24f3 Qz1bee Qze0 Qz18 Qz2c Qz2f2c Qz5d5 Qz81 Qz54 Qz55 Qz3161 Qz2f7c Qz2f67 Qz2f3b Qz1981 Qz1377 Qze97 Qz5 Qz670 Qz1e Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma paid_heap_from_fields input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
evaluate(function_body(opcode_decl op),e)=(r,t) ->finish_or_error r ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,relocated_segment a ptr b len ->
forall q,contained_word b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run Flow.
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
refine(paid_heap_from_tables input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain (N.le_trans _ _ _ Base(proj1 Lay)) _ Run Flow).
intros pre v tgt Prefix Path Data.
refine(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix _).
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
unfold funds_setup in Prefix;rewrite Prefix in RunW;injection RunW as <-.
lia.
Qed.
End Qz3164.

Module Qz3165.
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
Import HostMemory.
Import Qz223b Qz2517 Qz22eb Qz1623 Qzf0c Qzd4 Qz3 Qz188a Qz189f Qz1a9 Qz2ef7 Qz8b1 Qz480 Qz127b Qz23 Qz477 Qz24f3 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz2f2c Qz5d5 Qz81 Qz54 Qz2ffe Qz3159 Qz315a Qz3164 Qz2f7c Qz2f67 Qz1061 Qz3000 Qz2fff Qz2f69 Qz1981 Qze3 Qze97 Qz5 Qz12ab Qz1e Qz1345 Qz63.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma paid_handler_from_cells input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre rr,evaluate(funds_setup op,h)=(rr,pre) ->launch_flow rr ->quiet_cells a pre ev) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Cells.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached frame_dispatch_call a(function_body(opcode_decl op))e ->
state_frame e=state_frame a ->Qz2f2c.paid_ready e(opcode_decl op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables & Journal & Key).
exact(readable_input_rows e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
assert(All:quiet_packet_fields op a ev rec tail).
{ refine(paid_packet_from_cells input ctxt s0 k lower a u op ev rec root stack tail l D U P Site Body Low Op Nest X Arena _ Ready Cells _).
- intros e pre Rl Fe Prefix.
exact(receipt_paid_fit input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op (path_mapped _ _ _ _ M Rl) Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix).
- intros e y r Rl Fe Run Flow.
refine(paid_heap_from_fields input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail y r
D U P Site Rl Body Low Op (path_mapped _ _ _ _ M Rl) Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run _).
destruct Flow as[(v0 & ->)|(err & ->)];[exact Logic.I|reflexivity]. }
split.
- intros h y r At Eq Run;exact(All h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Stack:executing_stack_state y ev rec).
{ pose proof(path_mapped _ _ _ _ M At)as Mh.
refine(proj2(paid_op_pointer h y ev rec op _ Op Mh Fr Gap _ (Ready h At Eq) Run eq_refl _)exn eq_refl).
- intros pre rr Pre Flow.
assert(Slot:gas_cell h ev 112=gas_cell a ev 112)by(unfold gas_cell;now rewrite(f_equal (@memory 64 _)Eq:memory h=memory a)).
rewrite Slot.
exact(paid_setup_pointer input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site At Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Flow).
- intros en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(reached_trans _ _ _ _ _ _ At Inner)as Hit.
destruct(generic_publication_layout input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Hit)(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_intror Rows) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body ReturnG))ReturnG)
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & _ & Parent & _).
exact Parent. }
destruct Stack as((V & C & E & _) & _).
exact(conj V(conj C(conj E(All h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End Qz3165.

Module Qz3166.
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
Import extra.
Import alist.
Import Qz24fe Qz4f5 Qz3 Qz1 Qze05 Qz1a9 Qzde Qz1c59 Qzfc Qz23 Qz473 Qz24ff Qz1bef Qz1c2b Qz1bee Qz1f22 Qz18 Qz186f Qz2ac Qz24f9 Qz5d5 Qz31e Qz81 Qze3 Qz128a Qze97 Qz5 Qz1c57 Qz1cf9 Qz1e Qz173.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Definition above_continuation root (e o:S) ev rec site f args:=
forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->
Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
rjbL o ev rec z /\forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.

Theorem alive_above_continuation input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->forall a,w2n rec<=w2n a ->memory z a=memory en a.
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
exact High.
Qed.
Lemma alive_record_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
above_continuation(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(alive_inv_anch input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(alive_above_continuation input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(qbb_data o x _ ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.

Lemma readable_record_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz81.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
above_continuation(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(readable_inv_anch input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(readable_account_high input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) RM key Kp Ka Spen ltac:(lia) ltac:(lia) U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End Qz3166.

Module Qz3167.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz223b Qz22eb Qz2240 Qz1b56 Qzf0c Qz3 Qzf6f Qz1197 Qz2e76 Qz188a Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qzfc Qz8b1 Qz480 Qz127b Qz206d Qz24eb Qz24f3 Qz1f22 Qz18 Qz186f Qz872 Qz2ea0 Qz2e77 Qz2e99 Qz2e9c Qz2e9e Qz2eb2 Qz2e7e Qz5d5 Qze1 Qz31e Qz81 Qz54 Qz55 Qz3166 Qz302b Qz302c Qze3 Qze97 Qz5 Qz1e Qz207b Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_alive_record (o:S) input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
above_continuation(before_mark funds_mark(function_body f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
refine(alive_record_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter).
Qed.

Lemma paid_handler_record (o:S) input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
above_continuation(before_mark funds_mark(function_body f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(read_record_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.

Lemma paid_record_writers (o:S) input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
above_continuation(funds_setup op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(funds_setup op)e site x ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(paid_warm_seeds input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter). }
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(warm_inv_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here Seeds
x p ls rt r z At Ix Enter Run Fl).
- exact(warm_inv_record _ e o ev rec site args Me Fr Gap Here Seeds
x p ls rt r z At (conj(proj1 Ix)(proj1(proj2 Ix))) Enter Run Fl). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_record_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(runtime_readable_sender op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(paid_handler_record o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(paid_alive_record o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Qz3167.

Module Qz3168.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz2377 Qz223b Qz2227 Qz22eb Qz1b56 Qzf0c Qzd4 Qz3 Qz1197 Qz318 Qz188a Qz1a9 Qz4a Qzde Qz2c8 Qz480 Qz127b Qz1aff Qz477 Qz24f3 Qz1bee Qz18 Qz872 Qz2ac Qz2ea6 Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz3167 Qz3000 Qz3004 Qze3 Qze97 Qz5 Qz1e Qz12c1 Qz1345 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_setup_cells input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall pre r,evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
quiet_cells a pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:state_frame e=state_frame a)by exact Fe.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).

assert(MG:memory_globals e=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas e).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qz21bc.preserves_regions a y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(proj2(proj1(proj1(funds_prefix_watch a ev ev ev ev ev ev rec q Fr Gap Cls Hand
(fun _=>True)(fun _ _ _ _=>Logic.I)e pre _ r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & _) & B & A) Enter Eval Good.
assert(Keep:scratch_watch a ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ SiteE At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
exact(expand_scratch_watch start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good).
- assert(Wm:member_name setup_writers name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
destruct(paid_record_writers x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
x p ls rt out z At Ix Enter Eval Good)as(((Sz & _) & Bz & Az) & K).
destruct Watch as(_ & Bank & Slot).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(K q (proj1(proj2(proj2 Cls))))Slot)]].
assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply K.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(Bank base cap E F). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))Logic.I)
(conj(buffer_data_transfer a e ev MG Pb)Ah)).
Qed.
End Qz3168.

Module Qz3169.
Import Qz3029.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz207c Qz208f Qz22eb Qz1f4d Qz189f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz127b Qz23 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz46f Qz2ac Qz248f Qz5d5 Qz10 Qz15af Qz81 Qz54 Qz2ffe Qz234c Qz2f7a Qz3165 Qz3168 Qz2fa5 Qz2fb9 Qz2faa Qz2fac Qz1981 Qze3 Qzf0d Qz5 Qz2f7e Qz1e Qzc Qz12c1 Qz2e95 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_paid_handler input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->selected_transfer_targets start lower ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
packet_paid_handler start head lower bs tx msg fence first Live (fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x).
Proof.
intros D start U P At Paid RootAt Heap x y j Past On Run Next Cut Lx (Keys & Targets) Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(buffer_data_transfer x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail C Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets C Missing). }
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_ & Links & W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
refine(paid_handler_from_cells input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l
D U P Site Body Low Lop Nest X Arena Lay Links W1 W2 Pb Tables Targ Chain Jname _ _).
- intros h AtH En pre Prefix Time.
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2
(fun B=>Skip (proj1 B)) NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Pb Arena h pre AtH En Prefix Time))).
- intros h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
exact(paid_setup_cells input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Hit)) Eq Fr Gap Ex Arena Lay Links W1 W2 Pb Tables Targ).
Qed.
End Qz3169.

Module Qz316a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2ef1 Qz207e Qz2069 Qz8b7 Qz1b4 Qzf46 Qzf Qz1da Qz5d5 Qz81 Qz54 Qz3037 Qz3061 Qz234c Qz2fa4 Qz3029 Qz3028 Qz3169 Qz3036 Qz2fb9 Qz2faa Qz2fac Qzf0d Qz5 Qz2f7e Qz1e Qz2f20.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition launch_storage_ready (start:S) lower:=
forall head bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop),
let Active:=fun x=>Live x /\payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x in
let Aux:=fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x in
reached Qz1e.entry_call start driver head ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
selected_transfer_targets start lower /\all_creation103 start lower /\bb_aw_head start lower /\
packet_launch_route start head lower /\packet_quiet_handler start head lower bs tx msg fence first Active /\
packet_paid_handler start head lower bs tx msg fence first Active Aux /\
packet_create_handler start head lower bs tx msg fence first Active Aux.

Lemma launch_storage_ready_at input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->selected_transfer_targets start lower ->all_creation103 start lower ->
published_launches start lower ->bb_disp_res4 start lower /\Qz2fa4.payment_rejected start lower ->
launch_storage_ready start lower.
Proof.
intros D start U P Warm Paid Cr Launch Dispatch head bs pl rows n bo arr tx log buf msg fence first Live Active Aux At Source.
assert(RootAt:forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Active x ->
forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ intros x Past _ _ (H & Head);exact(proj2(proj2(proj2 Head)) Past H). }
pose proof(fun x (H:Active x)=>Source x(proj1 H))as Heap.
refine(conj Paid(conj Cr(conj Warm _))).
refine(conj(packet_launch_route_at input ctxt s0 k head lower D U P At Launch Dispatch)(conj _ (conj _ _))).
- refine(payment_quiet_handler input ctxt s0 k head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Active D U P _).
intros x Past On Time H;pose proof(proj2(proj2(proj2(proj2(RootAt x Past On Time H (dec_clock x) eq_refl)))))as J.
exact(conj(proj1 J)(proj1(proj2 J))).
- exact(payment_paid_handler input ctxt s0 k head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Active D U P At Paid RootAt Heap).
- exact(payment_create_handler input ctxt s0 k head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Active D U P At Warm Cr RootAt Heap).
Qed.
End Qz316a.

Module Qz316b.
Import Qz30cc Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2231 Qz235a Qz222a Qz2229 Qz2230 Qz3 Qz1899 Qz188a Qz1a9 Qzde Qz8b1 Qz1b4b Qz1b44 Qzd52 Qz3de Qz473 Qz1b4d Qz477 Qz1bee Qze0 Qz18 Qz186f Qz872 Qz2ac Qz5d5 Qz15af Qzf57 Qz81 Qz54 Qz55 Qz30ba Qz308e Qz1cc Qze3 Qz5 Qz1e Qz86c Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma quiet_bundle_exit input ctxt s0 k lower (s h t:S) f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz30c9.account_snapshot s x bs tx in
(forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->rejection_tail pre t ev ->
Layout t /\driver_stack_placed t).
{ intros pre ((Ex & _) & _) (L & Snap) Tail.
destruct(creation_site pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:copy_watch pre pre bs tx msg fence first ev rec (ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[split|exists ev,rec;auto].
+ exact(refund_bundle cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L).
+ exact(account_snapshot_trans s pre t bs tx Snap
(pin_refund_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path)). }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1b4b.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP L (ex_intro _ _ eq_refl) (One eq_refl))as(Pin & Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (One eq_refl) Pin)
(account_snapshot_frame s mid t bs tx (One eq_refl) Snap)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & L);exact(Reject t LiveP L(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End TrackCache.
End Qz316b.

Module Qz316c.
Import Qz30cc Qz30c9.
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
Import alignment.
Import Parameters.
Import Qz236f Qz2358 Qz2353 Qz269d Qz23d8 Qz26a7 Qz3 Qz188a Qz44f Qzde Qze50 Qz3d1 Qz480 Qz23 Qzd52 Qz1bee Qz18 Qz1374 Qz2c Qz2ac Qzf57 Qz81 Qz55 Qz308e Qz30ce Qz1cc Qze3 Qz5 Qz1e Qz86c Qz159 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma quiet_bundle_push input ctxt s0 k op (h pre en mid:S) ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body(opcode_decl op))h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->frame_record ev ->w2n rec+104<=w2n ev ->log_between en ev rec ->
current_chain en ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
heap_ptr_at mid stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz30c9.account_snapshot pre mid bs tx.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch ((Stack & _) & _ & Arena) Fr Sep Log Cs N Hz Al Lim Front Before After LayoutPre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:guest_arenas en).
{ unfold guest_arenas,arena_pointers;rewrite <-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_ & q & address & items & (_ & Cache) & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
split.
- refine(world_bundle cacheTag pre mid top stop bs pl rows n bo arr tx log buf msg fence first ws kb X
Htop Hz Al (conj Growth Lim) Dom Byte _ Before After Mem LayoutPre).
intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- exact(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre mid top LayoutPre Htop Dom Byte Mem).
Qed.
End TrackCache.
End Qz316c.

Module Qz316d.
Import Qz30c9.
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
Import alignment.
Import Parameters.
Import Qz2353 Qzd4 Qz3 Qz188f Qz188a Qz189f Qz44f Qz1a9 Qz3d1 Qz480 Qzd52 Qz473 Qz477 Qz1bee Qz18 Qz1374 Qz2c Qz5d5 Qz15af Qz81 Qz54 Qz316b Qz316c Qz308e Qz1cc Qze3 Qz5 Qz1e Qz3ca Qz159 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma quiet_bundle_handler input ctxt s0 k lower (s h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz30c9.account_snapshot s x bs tx in
(forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\(result=None ->gas_cell pre ev 88=gas_cell s ev 88)) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms (_ & _ & Chain) N Inv Hp Layout Prefix.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_bundle_exit cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap (proj1 Inv) _ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & _);exact(conj Bank Q).
- intros pre en mid E Data At Args Launch Live (Q & Snap) (v & Ret) Fin.
destruct(Hp v Ret)as(stop & Ptr & Al & Max).
pose proof Live as((Ex & Obs) & _).
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Ex)as St.
assert(Log:log_between en ev rec).
{ intros p Cell;apply(log_between_packet s ev rec (proj1(proj1(proj2 Inv))) p).
rewrite <-(proj2(proj2(Prefix pre None E I))eq_refl).
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:current_chain en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(transport_spill_links s en ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:heap_ptr_at mid stop)by(change(heap_ptr_at(state_frame mid)stop);rewrite <-Fin;exact Ptr).
destruct(quiet_bundle_push cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X
D (reached_trans _ _ _ _ _ _ Site Hit) Op E Data At Args Launch Live Fr Gap Log Cs N End Al Max Front Before After Q)as(Pin & Post).
exact(conj Pin(account_snapshot_trans s pre mid bs tx Snap Post)).
Qed.
End TrackCache.
End Qz316d.

Module Qz316e.
Import Qz30cc Qz30c9.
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
Import alignment.
Import Parameters.
Import Qzf64 Qz21bf Qz1cfd Qz2351 Qz21c1 Qzd4 Qz3 Qz3c9 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz3d1 Qz480 Qz127b Qzd52 Qz473 Qz1aff Qz477 Qz1bee Qz18 Qz872 Qz1374 Qz2ac Qz5d5 Qz15af Qz31e Qz81 Qz479 Qz54 Qz55 Qz30ba Qz316d Qz308e Qz30b5 Qz1cc Qz5 Qz1e Qz12c1 Qz1895 Qz159 Qz63 Qz4f Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_log_site (s:S) ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
(i=88) ->let a:=(ev+n2w i)%w in
kept_class ev rec a /\handler_outside ev rec a /\operand_untouched ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _) Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.

Local Opaque evaluate guest_table guestAst.

Section Prefix.
Context (h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\above_active_frame h x ev).
Definition bundle_setup (x:S):=
((copy_watch h x bs tx msg fence first ev rec (ev+n2w 88)%w /\Extra x) /\placed_frame_buffer x ev /\guest_arenas x) /\
record_words h x rec.

Definition setup_snapshot_call (root:prog 64) site f args:=
forall x p ls rt rv z,reached root h site x ->bundle_setup x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
finish_or_error rv ->bundle_setup z /\Qz30c9.account_snapshot x z bs tx.

Lemma quiet_bundle_prefix f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state h ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer h ev ->guest_arenas h ->Layout h ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
setup_snapshot_call (started_prefix(function_body f0)) site f args) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
rjbL h ev rec pre /\Layout pre /\Qz30c9.account_snapshot h pre bs tx /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(setup_log_site h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\Qz30c9.account_snapshot h x bs tx).
assert(Move:forall x y,setup_plain x y ev ->Tracked x ->Tracked y).
{ intros x y (Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_ & Dom & Byte & Low).
exact(account_snapshot_trans h x y bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((copy_watch h pre bs tx msg fence first ev rec a /\Tracked pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit (((Watch & Ext & Snap) & BG) & Rec) Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit (conj(conj(conj Watch Ext)BG)Rec) Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
exact(conj(conj(conj Wz(conj ExtZ(account_snapshot_trans h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(account_snapshot_start h bs tx)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q [[(i & I & ->)|Up] _];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.

Lemma quiet_bundle_sites input ctxt s0 k lower (s h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
setup_snapshot_call h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X (started_prefix(function_body f0)) site f args) ->
(Layout t /\Qz30c9.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Wr.
refine(quiet_bundle_handler cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp _).
intros pre result E Fl.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals s)as MG.
assert(Ah:guest_arenas h)by(unfold guest_arenas,arena_pointers;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
destruct(quiet_bundle_prefix h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind
(path_mapped _ _ _ _ Ms Hit) Fr Gap (executing_stack_data s h ev rec MG(proj1 Inv)) Before After
(buffer_data_transfer s h ev MG Buf) Ah
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)
Wr E Fl)as(L & Q & Snap & Log).
refine(conj L(conj (conj Q(account_snapshot_trans s h pre bs tx
(account_snapshot_frame s s h bs tx Eq(account_snapshot_start s bs tx)) Snap)) _));intro;rewrite Log;exact(f_equal(fun x=>gas_cell x ev 88)Eq).
Qed.
End TrackCache.
End Qz316e.

Module Qz316f.
Import Qz30cb Qz30f6 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz21bf Qz20f7 Qz2360 Qz26ec Qz2238 Qz26a1 Qz1d03 Qz2151 Qz8b7 Qzd4 Qz3 Qzd7b Qzde Qzd52 Qz473 Qz1f22 Qzf45 Qz18 Qz81 Qz316e Qz1cfb Qz5 Qzc08 Qz173 Qz4f Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma bundle_setup_warm_snapshot (h x z:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z /\Qz30c9.account_snapshot x z bs tx.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key (((Wx & Layout & High) & Bf & Ga) & Rx).
pose proof(proj1(proj2 Wx))as St.
destruct(setup_log_site x ev rec 88 Fr Gap St eq_refl)as(K & _ & Unt & Lev & Cell).
set(a0:=(ev+n2w 88)%w)in *.
assert(Clear:copy_clear ev rec a0).
{ refine(conj K(conj Unt(conj Lev _)));unfold a0;split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Layout as(Rt & item & address & items & (Placed & Cache) & Gaps & Loc & High0 & Saved & Sep).
assert(Seed:setup_context x bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) ev rec a0 x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(setup_warm_call x bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) x z ev rec a0 args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as(((Pres & Stack & Bank & Keep) & (R & C) & _) & BG).
destruct Key as(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(proj1(proj1 St))as Act.
pose proof(root_driver_memory_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)as Ry.
pose proof Ry as(a & b & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime en bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell en ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
pose proof(Qz1d03.warm_address_above en z ev a hp addr rv Fr M Act S168 Row Hp Lim Arg Body)as Above.
assert(S152:gas_cell en msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
split.
2:{ exact(account_snapshot_trans x en z bs tx
(account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx))
(warm_address_snapshot en z ev bs pl rows n bo arr tx log builder msg fence first a addr rv
Fr RM M Act S168 S152 Arg Body)). }
split.
2:{ exact(record_trans h x z rec Rx(record_scratch x z ev rec St Gap Above)). }
split;[|exact BG].
split.
- split;[exact(regions_compose h x z _ _ _ _ _ (proj1 Wx) Pres)|].
exact(conj Stack(conj Bank(eq_trans Keep(proj2(proj2(proj2 Wx)))))).
- split.
2:{ intros q End;rewrite <-(High q End);apply Above;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;change(w2n heap_limit)with scratchStart;lia. }
destruct(Pres X Rt)as(more & T & Inc).
split;[exact(runtime_subset z bs tx msg fence first X more T Inc)|].
exists item,address,items;refine(conj(conj _(C ws item kb Cache))(conj Gaps(conj Loc(conj High0(conj(R items Saved)Sep))))).
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Low & Top).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Bound;apply(setup_warm_band en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M Act Fr Ry Arg Body Low Top q);lia.
Qed.

Lemma bundle_setup_warm (h x z:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key Inv.
exact(proj1(bundle_setup_warm_snapshot h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r
M Fr Gap Before After Root Enter Body Fl Key Inv)).
Qed.
End TrackCache.
End Qz316f.

Module Qz3170.
Import Qz8b7 Qz30cb Qz30f6 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz1ef9 Qz21a3 Qz2360 Qz165e Qzd4 Qz17c Qzf98 Qz4a Qzde Qz1abc Qzd52 Qz473 Qz18 Qz1b1e Qz1c51 Qz31e Qz81 Qz316e Qz30ce Qz5 Qzdde Qz1e Qz159 Qz173 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma bundle_setup_expand_snapshot (start x t h:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t /\Qz30c9.account_snapshot x t bs tx.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After ((((R & Sx & Bank & Cell) & Layout & High) & Bf & Ba) & Rx).
pose proof(record_trans h x t rec Rx(record_extend start x t site ev rec args p ls rt r Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl))as KeepRec.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split.
2:{ pose proof Layout as(_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _).
refine(interval_accounts x t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ RM (fun _ _ W=>W) Dom Be _).
intros a _ End _ _;apply Low;exact End. }
split;[|exact KeepRec].
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 \/ i=168 \/ i=176 ->gas_cell t ev i=gas_cell x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split;[|exact(conj Bz Az)].
split.
2:{ split.
- pose proof Layout as(_ & item & address & inner & (_ & (hp & Ptr & Al & Max & _) & _) & _).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr).
refine(world_bundle cacheTag x t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Pt Al (conj(N.le_refl _)Max) Dom Be _ Before After _ Layout).
+ intros key [<-|[<-|[<-|[<-|I]]]].
4:exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (expand_body,u) (proj1 M) eq_refl _ _ Body).
4:apply K;cbn in I|-*;tauto.
all:match goal with |- FLOOKUP _ ?key=_ =>
destruct(proj1(Forall_forall _ _)expand_counter_frame key ltac:(cbn;tauto))as(Closed & Ok);
exact(run_keeps_key key expand_member Closed (expand_body,u) (proj1 M) Ok _ t Body)end.
+ intros q _ End;apply Low;change(w2n heap_limit)with scratchStart in Max;lia.
- intros q End;rewrite <-(High q End);apply Hz;[lia| |];intro E;subst q;rewrite Off in End by lia;lia. }
split.
- refine(regions_compose h x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(owning_heap_frame x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|rewrite <-Cell;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.

Lemma bundle_setup_expand (start x t h:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After Inv.
exact(proj1(bundle_setup_expand_snapshot start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r
Cs Root Here M Fe Gap Enter Body Fl Before After Inv)).
Qed.
End TrackCache.
End Qz3170.

Module Qz3171.
Import Qz30c9.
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
Import alignment.
Import Parameters.
Import Qz3 Qz1197 Qz189f Qz44f Qz1a9 Qz2c8 Qz3d1 Qz480 Qz127b Qzd52 Qz473 Qz18 Qz186f Qz872 Qz1374 Qz2ac Qz5d5 Qz15af Qz31e Qz81 Qz54 Qz3170 Qz316e Qz308e Qz1cc Qze3 Qz1e Qz159 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma quiet_bundle_writers input ctxt s0 k lower (s h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
reached(started_prefix(function_body f0))h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
Q x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->Q z /\Qz30c9.account_snapshot x z bs tx) ->
(Layout t /\Qz30c9.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q Wr.
refine(quiet_bundle_sites cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args Name Here x p ls rt rv z Visit Ix Enter Body Good.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ (reached_root (function_body f0) h) Visit Here)as(site' & Path & Call).
assert(At:reached(function_body f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply member_name_in in Name;cbn[setup_writers List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(bundle_setup_expand_snapshot cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite) Call
(path_mapped _ _ _ _ Ms LocalSite) Fr Gap Enter Body Good Before After Ix).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence) Visit Here (reached_trans _ _ _ _ _ _ Hit At)
Ix Enter Body Good (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qz3171.

Module Qz3172.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem quiet_warm_origin (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->launch_fn op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->
inner_read_setup (setup_prefix op)z P) ->
forall site x args p ls rt,reached(started_prefix(function_body f0))e site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
setup_key (set_locals ls(dec_clock x)) ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(setup_at_entry s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe (or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(early_cost op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(early_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(wcall_here _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:setup_key (set_locals ls(dec_clock x)) ev).
{ destruct(wmark(masked_operand_name op)site)eqn:Mk.
- apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
apply(setup_masked_key x ev ls Fe (proj1 Px));exact(warm_actual_operand x _ _ p ls rt (path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(remaining_warm_site op e x site args Op M At Here Mk)as(-> & ->).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_setup_route op Op)
z x delegated_warm (proj1 Mz) Rs eq_refl)as(mid & Price & Tail).
destruct(early_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz price_site price_descendants price_spine_checked(early_price_check op Op) _ mid Price eq_refl)as(Pm & _).
destruct(priced_relative (lookup_tail op) _ z mid x (masked_operand_name op) ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(binding_checks op Op))) ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad) Mz Fe Fe (or_introl eq_refl)Code Price Pm Tail)as(key & Word & Rel).
exists key;split;[|exact Rel];exact(warm_actual_operand x _ key p ls rt (path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.

Lemma quiet_bundle_reads input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations x z bs tx msg fence first /\Layout z /\Qz30c9.account_snapshot x z bs tx) ->
(Layout t /\Qz30c9.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Wr.
pose proof(proj1 Inv)as Ex.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:launch_fn op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(quiet_bundle_writers cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run)) Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(quiet_warm_origin s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_ & _ & _ & _ & R) & Key).
exact(bundle_setup_warm_snapshot cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At) Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:member_name setup_writers f=true /\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(early_record_writer input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk (proj1 W)(proj2 W) Here x p ls rt rv z At Bx Enter Eval Good)
as(((Sz & _) & Bz) & Keep).
enough(Result:preserves_reservations x z bs tx msg fence first /\Layout z /\Qz30c9.account_snapshot x z bs tx).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold gas_cell;rewrite Keep;[exact(Record i I)|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(regions_compose h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold gas_cell in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(started_prefix(function_body f0))h site x)in At.
rewrite <-Lf in At,Root,Cbk.
refine(fixed_early_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qz3172.

Module Qz3173.

Import Qz30cb Qz314b Qz30c9.
Import alignment.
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
Import Qz1280 Qz223e Qz21c0 Qz182f Qz8b7 Qzf0c Qz3 Qz1 Qzf90 Qze05 Qz189f Qz1a9 Qzde Qz3d1 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz206d Qz1c2b Qz24ec Qz24f3 Qz24f0 Qz24ed Qz1bee Qz12de Qz18 Qz186f Qz1374 Qz2ac Qz5d5 Qz15af Qz81 Qz11c8 Qz129a Qzf19 Qz54 Qz3172 Qz30ba Qz3030 Qz30fa Qz308e Qz30ce Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz159 Qz173 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma bundle_price_read input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys cost_program ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
fixed_read_seed ex bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
pinned_bundle cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
preserves_reservations ex ef bs tx msg fence first /\
pinned_bundle cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix (target & Sponge & Order & (RM & Cache & Idx) & Addr & Target) Run Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
split.
{ intros own R;exact(proj1(receipt_price_packet X input ctxt s0 k ex ef v lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run own R)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Layout:=fun x:state 64 HostMemory.HostMemory=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(price_suffix ex ef v (fun y=>rjbL ex ev rec y /\Layout y /\account_snapshot ex y bs tx) Mx Run _
(fun x X=>proj2(proj2(proj1 X))) _ _)).
{ intros x y E Dom B (Bx & Fx & Snap);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|exact(account_snapshot_trans ex x y bs tx Snap(snapshot_same_memory x y bs tx (f_equal fst E) Dom B))].
refine(refund_bundle cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (refund_memory x y _) Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step (Bx & Fx & Snap);split;[exact(fresh_light x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp & stop & [H Ptr Al Bounds _ _ Dom B Keep] & Keys & _).
split.
2:{ pose proof Fx as(_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & A & _) & _) & _).
refine(account_snapshot_trans ex x y bs tx Snap
(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first _ A (fun _ _ W=>W) Dom B _)).
intros h a Ph _ End _ _;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;exact(Keep a End). }
refine(world_bundle cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data ex ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
2:{ destruct(proj2(bundle_ext_read cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X
D Sys (reached_trans _ _ _ _ _ _ Visit In) U P ltac:(lia) KeyGap After Work
(ex_intro _ target(conj Sponge(conj Order(conj
(conj(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(linked_cache_state_frame ex en _ _ eq_refl Cache)(read_indexes_state_frame ex en _ _ eq_refl Idx)))
(conj eq_refl (lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)))))) Body
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz & Wz).
exact(conj Lz(account_snapshot_trans ex en z bs tx
(account_snapshot_frame ex ex en bs tx eq_refl(account_snapshot_start ex bs tx)) Wz)). }
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma bundle_code_snapshot input ctxt s0 k lower (s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
destruct Enter as(vs & _ & Found & _).
enough(Post:preserves_reservations en z bs tx msg fence first /\Layout z /\account_snapshot en z bs tx).
{ exact(conj(preserve_reservations_trans x en z _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ eq_refl)(proj1 Post))
(conj(proj1(proj2 Post))(account_snapshot_trans x en z bs tx
(account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx))(proj2(proj2 Post))))). }
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(bundle_ext_read cacheTag input ctxt s0 k lower s en z rv bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Index Eval Len).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(bundle_price_read input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Fr Gap (rjbL_data en x en ev rec eq_refl Bx) Index Eval Len).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(price_error_free en z ex C Eval).
Qed.

Lemma bundle_code_writer input ctxt s0 k lower (s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations x z bs tx msg fence first /\Layout z.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
destruct(bundle_code_snapshot input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index)
as(Res & Post & _).
exact(conj Res Post).
Qed.

Lemma quiet_bundle_complete input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
(Layout t /\Qz30c9.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena builder RM Lay Links W1 W2.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(quiet_bundle_reads cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow (proj1 Work) Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 _).
exact(bundle_code_snapshot input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap).
Qed.
End TrackCache.
End Qz3173.

Module Qz3174.
Import Qz30f1 Qz30c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz207c Qz21ab Qz8b7 Qz189f Qz1a9 Qz1b3 Qz1b0 Qz3d1 Qz127b Qz23 Qz1310 Qz18 Qz1374 Qz2ac Qz1b65 Qz248f Qz5d5 Qz81 Qzf19 Qz54 Qz3173 Qz22f1 Qz30ba Qz306b Qz3068 Qz308e Qz2fb9 Qz30bd Qzf0d Qz5 Qz1e Qz12c1 Qz159 Qz2e95 Qz63.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem quiet_dispatch_storage input ctxt s0 k lower (x u y:S) pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->state_frame y=state_frame u ->runtime_tables_owning y bs tx msg fence first owns ->
receipt_journal (dec_clock x) bs pl rows n bo arr tx log builder msg fence first ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->guest_arenas a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz30c9.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End (stop & _ & _ & _ & Ptr & Al & Max & _)
(_ & _ & Before & After & AW & Core & _ & Journal & _) Store Chain N Inv Buf Arena K Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW (proj1 Inv))as(RM & Links & W1 & W2).
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & Fit & _ & _ & _ & _ & Bs & Ts & _).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl (Store ev rec tail Chain))as Entry.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Entry) K)
as(_ & w & old & _ & Work & _ & _ & _ & Cache & _).
pose proof Seed as(_ & item & _ & _ & (_ & Pref) & _).
destruct(live_cache_unique a ws item w old (proj1 Pref)(proj1 Cache))as(-> & _).
destruct Chain as(E & Cur & Spill).
assert(Ca:current_chain a ev rec tail)by exact(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;right;now right).
refine(launch_dispatch_snapshot cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(quiet_bundle_complete cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed
(buffer_data_transfer x a ev eq_refl Buf) Arena RM Lay Links W1 W2).
intros v R;exists stop;split;[|exact(conj Al Max)].
change(heap_ptr_at(state_frame t)stop);rewrite <-(Fin v R),<-End;exact Ptr.
Qed.
End TrackCache.
End Qz3174.

Module Qz3175.
Import Qz30d7 Qz3150 Qz30cc Qz30c9 Qz261d.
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
Import Qz1c5b Qz229a Qz2434 Qz2629 Qz2437 Qz261c Qz2453 Qz2424 Qz20f7 Qz2244 Qz22eb Qz220e Qz182f Qz26b4 Qz2151 Qzd54 Qz8b7 Qz3 Qz1eb6 Qz1 Qz24f7 Qz44f Qz1a9 Qz23 Qz12a0 Qz18 Qz186f Qz185f Qz185e Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qz55 Qz300d Qz30d0 Qz30ba Qz308e Qz30ce Qz203d Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2.
Import Qz30d1 Qz1ef9 Qz17c Qz6ad Qze2e Qz927 Qz8e9 Qz8e8 Qzab6 Qz152b Qz876 Qz32a Qze1.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem attempt_nonce_snapshot sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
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
Tables z /\Key z /\pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx).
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

pose proof(indexed_transfer_lookup g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ account_block_key g bs ca \/
table_resident_key_at g tx 8 20 ca /\table_resident_key_at g bs 72 20 ca).
{ destruct(readable_key_reads bs tx msg fence first g ca Kg (proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(key_facts_of_lookup g bs tx ca (proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(root_getter_rows_placed input ctxt initial k lower initialized_attempt_tail d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items ca val ws item kb
D Origin Map Root (reached_trans _ _ _ _ _ _ Rd At) U P (conj Place Rows) Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(account_snapshot_trans s g z bs tx (account_snapshot_frame s s g bs tx E(account_snapshot_start s bs tx))
(get_account_snapshot_mode input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia) Floor (proj1 Ig) ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Snap).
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
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(account_snapshot_trans s z u bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(world_bundle cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).

assert(ReadTx:separated_account_commit_key tx ca \/created_key u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
destruct(transfer_early_commit u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At) Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & Move & _ & Early).

assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(commit_layout_snapshot bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) boot u last v ca inner ws item kb
Map (reached_trans _ _ _ _ _ _ Root Path) Base Span Gap Order High After New Buf Rows Cache A (readable_reserved _ _ _ _ _ _ _ Ku) Body)as(Slast & Rend & Cend).
split;[|exact(account_snapshot_frame s last t bs tx End(account_snapshot_trans s u last bs tx Su Slast))].
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
split;[exact(Move sel RT)|].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(cache_placed_slab u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.

Theorem indexed_nonce_snapshot sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->w2n(block_key_address bs)+64<=w2n log ->
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=guest_table)as C.
destruct dispatch_after_init_checked as(Closed & Base & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Root)as(q & st & Q & Init & From).
pose proof(reached_selected tail_marker _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_nonce_snapshot sel ws kb input ctxt initial k st s t ca lower bs pl rows n bo arr tx log buf msg fence first ret
D Init (reached_trans _ _ _ _ _ _ From Rd) U P M I Addr K J Floor Call Time Seed).
Qed.
End TrackCache.
End Qz3175.

Module Qz3176.
Import Qz3175 Qz30c9 Qz30cc.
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
Import HostMemory.
Import extra.
Import Qz2ef Qz238f Qz229a Qz2437 Qz22eb Qz182f Qzd54 Qz8b7 Qz3 Qz1 Qz1c1f Qz2ee9 Qz2502 Qz2ec4 Qz1c2a Qz2ebb Qz16fc Qz1a9 Qzde Qzfc Qzd52 Qz473 Qz1f22 Qz18 Qz186f Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz2efe Qz30d2 Qz301c Qz30d9 Qz30e0 Qz2f51 Qz30ba Qz2f52 Qz1483 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_registered sel ws kb input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt r z Route (Live & Bundle & Snap) Enter Body Fl.
split;[exact(creation_nonce_live input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal (ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank & Quiet & Words & Ix & Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(lreach_reached _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached frame_dispatch_call a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rh Reach)
(call_site_child x site _ args p ls rt Here Enter)).
- exact(proj2(cut_invocation_anchor a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(nonce_site h x child hit site args Mh Act L Here)as(Gas & Names & ->).
destruct(contract_at_live x child bs pl rows n bo arr tx log builder msg fence first
(contract_gas_for h x child msg Packet Gas Names) Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz238f.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz22eb.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz182f.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
destruct(indexed_nonce_snapshot cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv
D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time
(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(account_snapshot_trans a x z bs tx Snap
(account_snapshot_trans x c z bs tx (account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx)) Step))).
Qed.

Theorem creation_registered_to_start sel ws kb input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists m last,reached gc_body en gc_rest2 m /\Q m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last /\
(exists child,contract_for m child msg) /\
(forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:named_sender en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10 (split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(receipt_warmed_index msg a w s ev (path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(creation_nonce_registered sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R Body Low M Fr Gap)as Nonce.
destruct(registered_to_nonce_sites cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col (or_introl(conj eq_refl eq_refl)) At Journal (Contract _ _ At (or_introl eq_refl)))
Run Flow)as[Done|(m & last & Visit & Live & Tail & End)].
- now left.
- pose proof(Contract _ _ Visit (or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce gc_rest2 m _ (or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End TrackCache.
End Qz3176.

Module Qz3177.
Import Qz3175 Qz30c9 Qz30cc.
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
Import HostMemory.
Import extra.
Import Qz229a Qz21c0 Qz2e9 Qz10ff Qz8b7 Qz1005 Qzd7f Qz1623 Qze4b Qze49 Qz3 Qz1 Qz1c1f Qz1c2c Qz2ee9 Qz1c2a Qz2508 Qz1197 Qz450 Qz16fc Qz1a9 Qzde Qzfc Qz23 Qzd52 Qz473 Qz1b26 Qz477 Qze0 Qz18 Qze89 Qz2ac Qz5d5 Qz630 Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz301e Qz30d9 Qz3176 Qz2f44 Qz30ba Qz1483 Qze3 Qz5 Qz1cf9 Qz1010 Qz1e Qz8f2 Qz1b4c Qze4a.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma creation_child_registered sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (Live & Bundle & Snap) Enter Body Fl.
split;[exact(creation_child_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix & Quiet & Words & Idx & Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz450.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
split;[|exact(account_snapshot_trans a x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(refund_bundle cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x (set_locals ls(dec_clock x)) z (refund_same x (set_locals ls(dec_clock x)) eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.

Theorem creation_launch_registered sel ws kb input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists h z w last v,reached gc_body en gc_rest2 h /\Q h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\Q w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(creation_registered_to_start cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->Q pre).
{ intros pre v Prefix Good.
refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h pre _ v tail_effect
tail_pointer_check Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_registered sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first sc_mark gc_rest2 site args
D Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path sc_mark (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w gc_rest2 h /\
reached gc_body en (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w /\
evaluate(Seq sc_call(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w & last & Path & Visit & _ & Bind).
right;exists w,last;auto.
- exact(throwing_prefix_path _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w & last & Path & Visit & Bind)].
{ left;assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After z t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre w Fr Gap
(eq_sym Data) _ _ (Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Ret)|(_ & Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as <- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+ exfalso;exact(start_child_no_return w last ret Test).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End Qz3177.

Module Qz3178.
Import Qz30cc Qz30c9 Qz30d7.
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
Import alist.
Import extra.
Import Qz21bc Qz23b8 Qz21bf Qz23b0 Qz23b2 Qz23b1 Qz2389 Qz2351 Qz2e87 Qz44f Qzde Qz127b Qzd52 Qz41a Qz18 Qz2ac Qz308e Qz30ce Qz5 Qz159 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Packet.
Context (e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition creation_cache_watch (x:S):=
(((copy_watch e x ev ev ev ev ev ev rec watch /\
(pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot e x bs tx)) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words e x rec).

Lemma creation_pair_bundle second early:
w2n rec<=w2n watch ->mapped e ->keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pair_rule(creation_cut early second)e(creation_cache_watch).
Proof.
intros Level M Layout Floor Fe Gap Front Before After.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(heap_next hp size)).
{ destruct I as((((_ & Cell) & Ix & Snap) & Buf & Ga) & Words).
destruct(fresh_stack x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
assert(Iz:pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(world_bundle cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qz21bc.preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
assert(Sz:Qz30c9.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(account_snapshot_trans e x z bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz Sz))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch e en second _ M Layout (cut_discard_origin early second e en f args Visit))as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at entry(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells entry z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End Qz3178.

Module Qz3179.
Import Qz30cc Qz30c9 Qz30d7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bc Qz2375 Qz2244 Qz22eb Qz8b7 Qzd4 Qz3 Qz2e81 Qz2e80 Qz2e86 Qz2e8a Qze05 Qz44f Qz1a9 Qz4a Qzde Qz23 Qzd52 Qz12bc Qz1c1d Qz1bee Qz1f22 Qz18 Qzdf7 Qz185f Qz185e Qz2ac Qz24f9 Qz2e79 Qz5d5 Qz31e Qz81 Qz479 Qz11c8 Qz3178 Qz30d0 Qz2f8d Qz30ba Qz203d Qze3 Qz5 Qz1cf9 Qz1e Qz173.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_getter_bundle sel q ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order (Ie & (Idx & Target) & _) Level Here x p ls rt r z At ((((_ & Cell) & Seed & Snap) & Buf & Ga) & Words) Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(readable_inv_anch input ctxt s0 k lower a u e x ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(creation_runtime start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom & Byte & Keys & Writes) & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into (proj1 Ic) key Phase Addr Sp ltac:(lia) ltac:(lia) U P Body Time). }
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct Iz as((Sz & _) & Bz & Az).
refine(conj(conj(conj(conj Empty (conj Sz(conj _ (eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell) base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key /\ account_block_key c bs key \/
table_resident_key_at c tx 8 20 key /\table_resident_key_at c bs 72 20 key).
{ destruct(readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(key_facts_of_lookup c bs tx key (proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left]. }
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items key rv ws item kb
D M0 Site Rp U P (conj Place Rows) Before After Floor Work Mode Addr Body Time)as(Post & Next).
split.
2:{ exact(account_snapshot_trans e x z bs tx Snap(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor (proj1 Ic) key Mode Addr))). }
split.
+ exact(proj1(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key (readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic))) Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End Qz3179.

Module Qz317a.
Import Qz30cc Qz30c9 Qz30d7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz21bf Qz2375 Qz235a Qz2389 Qz22eb Qz21c1 Qz8b7 Qz2e8a Qz1197 Qz450 Qz3c9 Qz189f Qz44f Qz1a9 Qzde Qz127b Qz23 Qzd52 Qz473 Qz1aff Qz1be1 Qz41a Qz1c1d Qz477 Qz24eb Qz24f3 Qz1bee Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz3170 Qz3005 Qz3179 Qz3178 Qz30ba Qz316e Qz3004 Qz308e Qz30b5 Qze3 Qz5 Qz1e Qz2eb5 Qz63 Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma expand_create_bundle sel ws kb (start e x z:S) site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear ((((_ & Cell) & Bundle & Snap) & Buf & Ga) & Words) Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(expand_scratch_watch start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga)) Enter Body Fl)as(Cz & Bz & Az).
pose proof(expansion_record start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(setup_log_site x ev rec 88 Fr Gap (proj1 Cell) eq_refl)as(_ & _ & _ & _ & Slot).
assert(Id:preserves_regions x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(bundle_setup_expand_snapshot cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After
(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))
as((((_ & Stored & _) & _) & _) & Step).
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cz)(conj Stored(account_snapshot_trans e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.

Lemma creation_setup_bundle sel ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot e x bs tx).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 (Old & Snap);split.
- exact(pinned_operand cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (proj1 D0) Old).
- destruct D0 as((_ & Dom & Byte & Below) & _).
exact(account_snapshot_trans e x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)). }
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(creation_pair_bundle cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf
Before After C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(creation_getter_bundle cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(account_snapshot_start e bs tx)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma creation_bundle_prefix_at sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
pinned_bundle cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target pre r Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(creation_site e ev rec 112 Fr Gap (proj1(proj1 I)) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qz68.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(creation_setup_bundle sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After (pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)
U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)
as(((_ & Stored & Snap) & _) & _).
exact(conj Stored(account_snapshot_trans a e pre bs tx (account_snapshot_frame a a e bs tx Ea(account_snapshot_start a bs tx)) Snap)).
Qed.
End TrackCache.
End Qz317a.

Module Qz317b.
Import Qz30c9 Qz30cc.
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
Import HostMemory.
Import extra.
Import Qz2376 Qz229a Qz242a Qz1862 Qz22eb Qz2351 Qz21c0 Qz8b7 Qzd4 Qz1 Qz1c1f Qz2eb6 Qz2ee9 Qz1c20 Qz1c2a Qz189f Qz16fc Qz44f Qz1a9 Qz127b Qz23 Qz1b4b Qzd52 Qz473 Qz1aff Qz1bed Qz477 Qz1c2b Qz24eb Qz24f3 Qz18 Qz1374 Qz2ac Qz5d5 Qze93 Qz81 Qz11c8 Qz54 Qz55 Qz2f57 Qz3008 Qz30d9 Qz3177 Qz300a Qz317a Qz2f45 Qz30ba Qz2efd Qz3000 Qz308e Qz1981 Qze3 Qz5 Qz1e Qz8f2 Qz2eb5 Qz63.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma creation_bundle_exit sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first buf d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
(forall w last v,reached frame_dispatch_call a sc_call w ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
pinned_bundle cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot w last bs tx) ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot a t bs tx.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain (_ & _ & Setup) Run Flow Sender Child.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(creation_bundle_prefix_at cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Ix & Pass).
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:quiet_cells a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(packet_reservations_trans a pre en _ _ _ _ _ _ Pass (packet_reservations_frame pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre & Spre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(account_snapshot_frame a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(gc_body,en)=(rr,mid) ->finish_or_error rr ->
(pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot a mid bs tx) /\
(startup_stack mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(creation_launch_registered cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Journal (conj Init(conj Ben Sen)) BodyRun Good)
as[(((((St & _) & _) & _) & _) & Done)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:create_flow rr).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V (proj1(proj1(proj1(proj1 Live)))) Call Rest F)as Launch.
split;[|right;destruct Cases as[(_ & Ret)|(_ & Err)];auto].
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> & _)|(-> & Err)];auto. }
destruct(Child w last v (reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Call))
Iw Launch Test ChildCase)as(Blast & StepChild).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Blast)
(account_snapshot_frame a last mid bs tx Exit(account_snapshot_trans a w last bs tx (proj2(proj2 Iw)) StepChild))). }
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
+ destruct(Step _ Throw eq_refl)as((Pin & Snap) & _).
exact(conj(pinned_frame cacheTag mid t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Pin)
(account_snapshot_frame a mid t bs tx Back Snap)).
+ set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1c20.frame_set_var mid _ val _).
assert(Out:pinned_bundle cacheTag w bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot a w bs tx).
2:{ exact(conj(pinned_frame cacheTag w t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back(proj1 Out))
(account_snapshot_frame a w t bs tx Back(proj2 Out))). }
destruct(Step _ Call Logic.I)as((Bmid & Smid) & Alt).
pose proof(account_snapshot_frame a mid post bs tx F Smid)as Spost.
pose proof(pinned_frame cacheTag mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Bmid)as Bpost.
destruct Alt as[St|[E|(ex & E)]].
* assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
(startup_stack_data mid post ev rec (f_equal (@memory_globals HostMemory.HostMemory) F) St) Tail Go)as Refund.
exact(conj(refund_bundle cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Refund Bpost)
(account_snapshot_trans a post w bs tx Spost
(pin_refund_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel post w Bpost Refund))).
* injection E as H;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
split;[|exact(account_snapshot_frame a post w bs tx ltac:(rewrite(Qz1b4b.started_skip post w ret Hs Tail);reflexivity) Spost)].
exact(pinned_frame cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After ltac:(rewrite(Qz1b4b.started_skip post w ret Hs Tail);reflexivity) Bpost).
* discriminate E.
Qed.
End TrackCache.
End Qz317b.

Module Qz317c.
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
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma paid_dispatch_bundle input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>(Ready u /\Step u) /\account_snapshot p u bs tx) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Before After site args Here x b ls rt r y At ((Init & Old) & Snap) Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below.
destruct Old as(_ & item & address & inner & (_ & Cache) & _).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above Below Run Flow).
}
split;[|exact(account_snapshot_trans p x y bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep))].

split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- refine(world_bundle cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr End Align Span Dom Byte _ Before After Keep Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run).
Qed.
End Prologue.
End TrackCache.
End Qz317c.

Module Qz317d.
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
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma paid_emit_bundle input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Ready x ->Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y /\account_snapshot x y bs tx.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Low.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
split;[|exact(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep)].
refine(world_bundle cacheTag x y hp top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Align Span Dom Byte _ Before After Keep Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(run_keeps_key _ _ C (function_body guestFn_emit_transfer_log,x)(proj1 Mx) B _ _ Run).
Qed.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma paid_bundle_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma paid_prologue_bundle input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t /\account_snapshot p t bs tx) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Both u /\account_snapshot p u bs tx) site(strlit "run_precompile")args) ->
Both z /\account_snapshot p z bs tx.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
set(Tracked:=fun u=>Both u /\account_snapshot p u bs tx).
assert(Data:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte (Ix & Sx);split;[exact(paid_bundle_data x y Eq Dom Byte Ix)|].
exact(account_snapshot_trans p x y bs tx Sx
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y (proj2 Ix) Dom Byte
(fun a _=>f_equal(fun d=>fst d a)Eq))). }
refine(checked_effects_sound prologue p Tracked Data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(conj Init(account_snapshot_start p bs tx)) Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At (Prev & Sx) Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev))as TablesX.
destruct(paid_emit_bundle input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F Before After TablesX
(proj2(paid_bundle_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev)) Body)as(Pin & Snap).
split;[split;[|exact Pin]|].
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(account_snapshot_trans p x y bs tx Sx(account_snapshot_trans x (set_locals ls(dec_clock x)) y bs tx
(account_snapshot_frame x x (set_locals ls(dec_clock x)) bs tx eq_refl (account_snapshot_start x bs tx)) Snap)).
Qed.
End Prologue.
End TrackCache.
End Qz317d.

Module Qz317e.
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
Import Qz1ef9 Qz3 Qz17c Qz2ee Qz3c8 Qz3e4 Qz4a Qz2c2 Qzde Qz8b1 Qzd52 Qz3de Qz473 Qz18 Qz3dc Qz81 Qz54 Qz30ba Qz308e Qz30b5 Qz30ce Qz1576 Qz5 Qz18a1 Qz18ac Qz3db Qz159.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (bs pl rows n bo arr tx log buf msg fence first kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Lemma paid_start_frame (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof. exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After). Qed.

Lemma paid_start_bundle (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Step z /\account_snapshot en z bs tx) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t /\account_snapshot s t bs tx.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before /\account_snapshot s before bs tx).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
destruct(Keep en z _ Site Entry B Logic.I)as(Pin & Snap).
exact(conj(paid_start_frame z before S0 Pin)
(account_snapshot_frame s z before bs tx S0(account_snapshot_trans s en z bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) Snap))).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(exception_catalog_footprint st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
destruct(Keep en z _ Site Entry B eq_refl)as(Pin & Snap).
pose proof(paid_start_frame z st Hst Pin)as Init.
pose proof(proj1 Init)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys by(left;reflexivity);exact H).
split.
2:{ refine(account_snapshot_frame s u before bs tx Res(account_snapshot_trans s st u bs tx
(account_snapshot_frame s z st bs tx Hst(account_snapshot_trans s en z bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) Snap))
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X st u hp Init H D Byte _))).
intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
apply(paid_start_frame u before Res).
refine(world_bundle cacheTag st u hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H Hu Al (conj(N.le_refl _)Lim) D Byte _ Before After _ Init).
+ intros key [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
4:exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,st)(proj1 Mst) eq_refl _ _ Hand).
4:exact(Keys _ (or_intror(or_introl eq_refl))).
4:exact(Keys _ (or_intror(or_intror(or_introl eq_refl)))).
all:set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt"));
refine(run_keeps_key _ allow _ ((function_body guestFn_frame_exception),st)(proj1 Mst) _ _ _ Hand);vm_compute;reflexivity.
+ intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Pre as(R & Prev & Snap).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
}
split;[|exact(account_snapshot_frame s last t bs tx End(account_snapshot_trans s before last bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X before last Prev D Byte Low)))].
apply(paid_start_frame last t End).
apply(pinned_operand cacheTag before last bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Prev].
exact(conj G(conj D(conj Byte Low))).
Qed.
End Prologue.
End TrackCache.
End Qz317e.

Module Qz317f.
Import Qz30c9 Qz30cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz229a Qz261c Qz1f3f Qz182f Qz225b Qz10d5 Qzd54 Qz8b7 Qzd4 Qz3 Qz17c Qz450 Qz150a Qz1a9 Qzde Qze50 Qz32a Qz8b1 Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz473 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz3dc Qz1ec8 Qze1 Qz31e Qz1d56 Qz81 Qz11c8 Qz308e Qz30b5 Qz3153 Qze3 Qzf0d Qz5 Qz670 Qz12ab Qz1e Qz8f2 Qz6ac.
Import Qz233a Qz261d.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_reserved_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>pinned_bundle cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->
witness_cache_after_workspaces start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
runtime_tables_owning t bs tx anchor fence first X ->Step t /\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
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
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f3f.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,separated_block_account_key block key \/reserved_address_key en block tx anchor fence first key ->
separated_block_account_key block key \/reserved_address_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(reserved_address_key_keep en m _ _ _ _ _ _ Preserve K)]. }

intro Rt.
assert(Input:pinned_bundle cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(pinned_operand cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_ & item & address & inner & Place & Gap0 & JGap & High & Rows & Sep).
assert(Gap:journal_cache_gap j inner item).
{ intros b0 len c size [(-> & ->)|(q0 & I & Seg)] Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(transfer_placed_snapshot input ctxt s0 k ws item inner m t v lower buf address (pin_floor tx cacheTag) kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey (conj Rows Place) Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as((Next & Post) & Snap).
split;[|exact(account_snapshot_trans en m t block tx
(pin_low_snapshot cacheTag block pl rows n bo arr tx j buf anchor fence first ws kb X en m Old Dom
(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)) Snap)].
split;[exact Rt|].
exists item,address,inner;exact(conj Post(conj Gap0(conj JGap(conj High(conj Next Sep))))).
Qed.

Theorem transfer_switch_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>pinned_bundle cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->
witness_cache_after_workspaces start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
runtime_tables_owning t bs tx anchor fence first X ->Step t /\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
exact(transfer_switch_reserved_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To
(readable_reserved _ _ _ _ _ _ _ SR) (readable_reserved _ _ _ _ _ _ _ RR)).
Qed.
Theorem transfer_switch_reserved buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>pinned_bundle cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->
witness_cache_after_workspaces start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
runtime_tables_owning t bs tx anchor fence first X ->Step t.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT.
exact(proj1(transfer_switch_reserved_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT)).
Qed.



End TrackCache.
End Qz317f.
