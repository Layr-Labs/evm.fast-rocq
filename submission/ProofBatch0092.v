From Candidate Require Import ProofBatch0064 ProofBatch0065 ProofBatch0056 ProofBatch0053 ProofBatch0039 ProofBatch0021 ProofBatch0002 ProofBatch0000 ProofBatch0004 ProofBatch0001 ProofBatch0013 ProofBatch0010 ProofBatch0081 ProofBatch0080 ProofBatch0044 ProofBatch0006 ProofBatch0091 ProofBatch0040 ProofBatch0069 ProofBatch0051 ProofBatch0011 ProofBatch0083 ProofBatch0054 ProofBatch0014 ProofBatch0007 ProofBatch0023 ProofBatch0030 ProofBatch0082 ProofBatch0076 ProofBatch0029 ProofBatch0057 ProofBatch0078 ProofBatch0089 ProofBatch0063 ProofBatch0003 ProofBatch0038 ProofBatch0034 ProofBatch0090 ProofBatch0024 ProofBatch0075 ProofBatch0066 ProofBatch0072 ProofBatch0070 ProofBatch0084 ProofBatch0073 ProofBatch0058 ProofBatch0043 ProofBatch0022 ProofBatch0041 ProofBatch0071 ProofBatch0035 ProofBatch0055 ProofBatch0036 ProofBatch0077 ProofBatch0050 ProofBatch0048 ProofBatch0059 ProofBatch0074 ProofBatch0088 ProofBatch0067 ProofBatch0085 ProofBatch0012 ProofBatch0009 ProofBatch0027 ProofBatch0025 ProofBatch0062 ProofBatch0060 ProofBatch0068 ProofBatch0028 ProofBatch0032 ProofBatch0045 ProofBatch0033 ProofBatch0037 ProofBatch0005 ProofBatch0020 ProofBatch0052 ProofBatch0047 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0042.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib.Logic Require FunctionalExtensionality.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Qz2080.
Import Qz12fe Qz133c Qze99 Qzd5d Qz670 Qzd65.
Import Qz2ac.
Import Qz4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import Qz23.
Import Qz2c Qz4a.
Import Qz1a9 Qz18 Qz159.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1b10 Qz1ab1 Qz8f2 Qz1aac Qzd4.

Import Qz207f Qz12b0 Qz129a Qz12cd Qz6f5.
Theorem blockhash_read_handles input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 64)) ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
lookup_handles out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix Warm Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Warm as(ev & rec & ca & cb & Fe & Low & Gap & St & Rp & _).
pose proof Rp as(hp0 & _ & _ & _ & Hp0 & Al & Hi0 & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n heap_limit)with scratchStart in Hi0.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).

destruct(anc_interval_dispatch start a out ev rec (n2w 64) bs Ms Site ancestor_byte_checked Fetch Fe Low Gap St Bs ltac:(lia) Call)as(_ & Keys & W).
assert(Next:heap_ptr_at out hp0)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
destruct(Qz207f.leaf64 input ctxt s0 k a out (n2w 64) bs pl rows n bo arr tx log builder msg fence first
D Site eq_refl Fetch Warm Call)as(_ & _ & _ & _ & _ & _ & _ & _ & New & _).
destruct Ix as((_ & Cache & Idx) & Order).
split;[split;[exact New|split]|].
- set(lo:=(bs+n2w 72)%w).
assert(Bound:w2n lo=w2n bs+72)by(unfold lo;apply frame_slot_offset;pose proof(w2n_lt hp0);lia).
apply(linked_cache_block_words a out hp0 hp0 lo tx (block_key_address bs) Cache Hp0 Next (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte).
intros x L H;apply W;lia.
- apply(read_indexes_transfer a out bs pl rows n bo arr tx log builder msg fence first hp0 hp0 Rp Idx Hp0 Next (N.le_refl _) Dom Byte).
+ unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp0);lia);lia.
+ unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp0);lia);lia.
+ intros base off q Which Slot Row Away b len x Seg [L E].
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments a hp0 _ _ _ _ Rep Base Str b len Seg)as(FloorB & Size & Roof).
assert(P:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
- assert(Slots:forall i,i+8<=176 ->load_table(memory out)msg i=load_table(memory a)msg i).
{ intros i Fit;unfold load_table;rewrite W;[reflexivity| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp0);lia);lia. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
End Qz2080.

Module Qz2081.
Import Qz2ac.
Import Qz4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import Qz23.
Import Qz2c.
Import Qz1a9 Qz18 Qz159.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1b71 Qz8f2 Qz152c Qz1aac Qz1aad Qzc49 Qz17c Qz6ac.
Import Qz6ad.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1321 Qz1323 Qz670 Qz12fe Qz4f Qz159.

Import Qz1c74 Qzdef Qzd65 Qz133c.
Import ListNotations.
Theorem tload_read_handles input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 92)) ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
lookup_handles out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix (ev & rec & ca & cb & Fe & Low & Gap & St & Rp & _) Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0 & _ & _ & _ & Hp0 & Al & Hi0 & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n heap_limit)with scratchStart in Hi0.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(block_key_address bs)+52<=scratchStart)by lia.
destruct(tload_hole_dispatch input ctxt s0 k a out ev rec kb(block_key_address bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_ & Keys & Wint).


destruct(lookup_layout_exists a bs pl rows n bo arr tx log builder msg fence first Ix)
as(h & old & fresh & warm & L).
pose proof(proj1 L)as Layout.
pose proof(proj1 Layout)as Ptr;unfold heap_ptr_at in Ptr;rewrite Hp0 in Ptr;injection Ptr as <-.
assert(Next:heap_ptr_at out hp0)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(proj2(indexed_lookup_layout_frame a out bs pl rows n bo arr tx log builder msg fence first
hp0 hp0 old fresh warm L Next Al (conj(N.le_refl _)Hi0) (Keys (strlit "bs") ltac:(cbn;auto)) (Keys (strlit "ts") ltac:(cbn;auto)) Dom Byte _)).
intros x Cell.
pose proof(lookup_layout_above_block a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
pose proof(lookup_layout_below a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Above.
apply Wint;[split;[right;lia|]|lia].
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;apply Qzdef.active_key_region).
specialize(Away _ _ b len Key Seg);unfold segment_apart in Away;lia.
Qed.
End Qz2081.

Module Qz2082.
Import Qz8c.
Import Qz8b7.
Import Qz205b.
Import Qz1b9.
Import Qz1374 Qz8b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz8b1 Qz1da Qz81 Qze3 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ac Qz1b0 Qz1b3 Qz55.
Import Parameters.
Import SourceSemantics.
Import Qz205d Qz3d1 Qz1be6 Qz188f Qz3b9 Qz189a Qzf46.
Import Qz2c Qz4a.
Import Qz1a9 Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qzf64.
Import Qz205d Qz1375 Qz1374.
Import Qz1aea Qz1afa Qz1b4 Qz1b42 Qz189f Qz1893 Qz205f Qz1981.
Import Qz200f Qz1f4a.
Section Stable.
Context (start:state 64 HostMemory.HostMemory)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
(* Handler interface for iterations that leave the continuation chain in place.
   The iteration supplies the frame for suspended allocation headers. *)
Definition stable_handler_at (code:N)(en:state 64 HostMemory.HostMemory):Prop:=
forall u root stack ev rec tail l,
reached Qz1e.entry_call start frame_dispatch_call en ->
eval en frame_opcode_fetch=Some(ValWord(n2w code)) ->mapped en ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l en ->
reserved_chain en bs tx msg fence first ((ev,rec)::tail) ->
packet_prefix_owned en bs tx msg fence first ->
evaluate(frame_dispatch_call,en)=(None,u) ->
reserved_chain u bs tx msg fence first((ev,rec)::tail) /\
(exists l',xinv ev rec tail l' u) /\observed_equal en u ev rec /\
packet_prefix_owned u bs tx msg fence first /\
forall parent prev,List.In(parent,prev)tail ->
(forall b len,packet_allocations u parent b len ->packet_allocations en parent b len) ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo.

Definition stable_handler (code:N):Prop:=forall en,stable_handler_at code en.

Lemma stable_iteration head x y j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start driver head ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->Head(dec_clock x) ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
stable_handler_at(w2n b)(frame_call_state(before_selection(dec_clock x))pc) ->Head y.
Proof.
intros M At Past On Step Live W NC Pc Fetch Handle.
assert(Loop:reached Qz1e.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd & Witness & Sep).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l & Xs) & _).
pose proof(CR ev rec tail Cs)as Cc.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(fetched_byte_agrees(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Bn:eval en frame_opcode_fetch=Some(ValWord(n2w(w2n b))))by(change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:reserved_chain en bs tx msg fence first((ev,rec)::tail))by exact(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).

destruct(Handle u root stack ev rec tail l Site Bn Men Nest Xen Cen
(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness)Call)
as(Cu & (ly & Xu) & Ob & Owned & Protect).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(MG:memory_globals y=memory_globals u)by exact(f_equal(@memory_globals _)End).
assert(Cy:reserved_chain y bs tx msg fence first((ev,rec)::tail))
by exact(reserved_chain_mg u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail ly y)by exact(xinv_data u y root stack ev rec tail ly Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:observed_equal(dec_clock x)y ev rec)by(intros a Cond;change(memory(state_frame y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(reserved_unchanged_chain start(dec_clock x)y ev rec tail ly bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(preserve_driver_chains start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(chain_determined y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(tail_separated_frame u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).

pose proof(tail_separated_frame(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(nested_records_above _ _ _ _ _ Nest parent prev I)as(Above & Fp).
assert(Hi:above_active_frame en u ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite frame_slot_offset in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }

exact(Protect parent prev I (parked_allocations_high en u ev parent prev Hi Fp Above (proj1(proj2(proj1(proj2 Xen)))parent prev I)) (Earlier parent prev I)).
Qed.
End Stable.
End Qz2082.

Module Qz2083.
Import Qz1f4d.
Import Qz1b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3 Qzc Qz10 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz23 Qzf46.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1b4.
Import Qz127b Qz63 Qz5f7 Qz5d5 Qz450 Qz189a Qze3.
Import Qz8c Qze1 Qz1ff7 BBPc Qz2008 Qz1af9 Qz189e Qzde Qz31e Qz2e5 Qz81 Qz1a9 Qz1b0 Qz2ac Qz1b9 Qz188a.
(* Derive the frame memory cursor comparison for the selected call, with the
   local lower cutoff. Only the handler's bank and buffer effects are needed. *)
Lemma packet_buffer_dispatch input ctxt s0 k lower head x y j pc0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc0 ->
let a:=frame_call_state(before_selection(dec_clock x))pc0 in
(forall u,reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words a u ev rec /\placed_frame_buffer u ev) ->
banked_buffer_head start y.
Proof.
intros D start U P At Past On Run Cut Bx W NC P0 a Handle.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qze3.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(iteration_launch_results_pc _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc & u & Pc & Site & Body & Ey)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qze3.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
rewrite P0 in Pc;injection Pc as <-.
exact(disp_observed_lift start x y u _ Bx Run Ey P2 (Handle u Site Body(path_mapped _ _ _ _ M Site)Arena)).
Qed.
End Qz2083.

Module Qz2084.
Import Qzd65.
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
Import Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz184e Qz159.
Import Qz1f4a Qze97.
Import Qz1321 Qz1c74 Qz1850 Qz156a Qz156b Qze99 Qzed2 Qzd52 Qz1ba Qzc08 Qz670 Qz200f Qz1386 Qz4f.
(* Reconstitute separation for the same row identifiers at the new heap. *)
Lemma packet_from_rows {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->apart_from(packet_allocations s parent)r) ->
packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & (rn & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor) Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q & I & E).
destruct Rt as(h & old & fresh & warm & Lay).
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(reusable_address_unique s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.

Import Qz6aa Qz6a8 Qzc0c Qz6a5 Qzd60 Qz8c5 Qzd4 Qz4a.
(* The block's scratch words at offsets 56 and 64 are not table handles. *)
Lemma packet_layout_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word msg 176 a ->memory t a=memory s a) ->
(forall r b len a,List.In r((old++fresh)++warm) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros (H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Stop Al Span BG TG Dom Byte Fields KeepTx KeepMsg Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds Keep. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _ (or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact KeepTx]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact KeepMsg]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
exact(Keep r b len a I Seg Word).
Qed.

Theorem packet_region_step {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:
packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall a,contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a) ->
(forall b len a,w2n bs+80<=w2n b ->w2n b+len<=w2n hp ->contained_word b len a ->
(forall base size,message_table_regions bs pl rows n bo arr tx log builder fence first base size ->segment_apart base size b len) ->
memory t a=memory s a) ->
(forall b len,packet_allocations t parent b len ->packet_allocations s parent b len \/w2n hp<=w2n b) ->
packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Fields Keep Segments Alloc.
destruct(packet_live_rows s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L & Rows & Apart).
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hq & old & fresh & warm & Lay) & _ & Ext & _) & _).
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hq old fresh warm)in Lay.
pose proof(heap_fold s hp hq H(proj1 Lay))as E;subst hq.
pose proof Lay as(_ & _ & _ & _ & TX & FM & MF & FH & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell.
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext I Seg).
destruct(proj1(proj1 Gr r I))as(B & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg)as(_ & _ & End).
apply(Segments b len a);[assumption|exact End|exact Cell|].
intros base size Own;exact(proj2(proj1 Gr r I) _ _ _ _ Own Seg). }
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(packet_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span
(Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byt Fields).
- intros a C;apply Keep;now left.
- intros a C;apply Keep;right;now left.
- intros r b len a I;exact(Row r(in_or_app _ _ _(or_intror I))b len a). }
apply(packet_from_rows t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
2:{ intros r I b len c k A Seg;destruct(Alloc b len A)as[Old|New];[exact(Apart r I b len c k Old Seg)|].
destruct(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first L r Ext I hp old fresh warm Lay))as(B & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide c k Seg)as(_ & _ & End);right;lia. }
apply(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;now left.
- intros a Cell;apply Keep;right;now right.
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

Theorem packet_interval {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:
packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall b len,packet_allocations t parent b len ->packet_allocations s parent b len \/w2n hp<=w2n b) ->
packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Keep Alloc.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hq & old & fresh & warm & Ptr & _ & _ & _ & Tx & FM & MF & FH & _) & _) & _).
pose proof(heap_fold s hp hq H Ptr)as E;subst hq.
apply(packet_region_step s t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop Live H Pt At Span Before After Dom Byt Keys);[| | |exact Alloc].
- intros row I.
assert(R:record_offset row+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros a C;apply Keep;unfold contained_word in C;lia.
- intros b len a Lo Hi C _;apply Keep;unfold contained_word in C;lia.
Qed.
End Qz2084.

Module Qz2085.
Import Qz3 Qz4f.
Import Qz205b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import Qz23.
Import Qz2c Qz4a.
Import Qz1a9 Qz18 Qz159.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1682.
Import Qz1899.
Import Qz1b10 Qz1ab1 Qz1b71 Qz8f2 Qz152c Qz1aac Qz1aad Qzc49 Qz17c Qz6ac Qzdf7 Qz6aa Qz6a8 Qz6a5 Qzd4 Qzde Qz1895 Qz3c9 Qz1576 Qz188a Qz138b Qz5d5.
Import Qz6ad.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Lemma lookup_counters op:op=64 \/op=92 ->counter_route(n2w op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Theorem packet_system_key input ctxt s0 k sys lower bs log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n(block_key_address bs)+64<=w2n log.
Proof.
intros D start Sys Time U P Bs J.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo & Gap & Hi & Bo & G).
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs' & Bs' & K).
rewrite Bs in Bs';injection Bs' as <-.
destruct(G _ _(reached_root _ _))as(J0 & _ & S1);destruct(K _ _(reached_root _ _))as(_ & S2).
rewrite J in J0;injection J0 as <-;rewrite S2 in S1;injection S1 as <-;exact Gap.
Qed.

(* Both handlers may overwrite scratch words. Retain the block slots that
   identify tables and the interval above the record outside the key. *)
Theorem lookup_effects input ctxt s0 k (a out:state 64 HostMemory.HostMemory) ev rec op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
(op=64 \/op=92) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
packet_prefix_owned a bs tx msg fence first ->
evaluate(frame_dispatch_call,a)=(None,out) ->
storage_key_order bs tx /\
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell out bs(record_offset row)=gas_cell a bs(record_offset row)) /\
(forall hp,heap_ptr_at a hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->
(w2n addr+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n addr) ->memory out addr=memory a addr).
Proof.
intros D start Site Cases Fetch M Fe Gap Sx (P & Rp & Pfx & Pk) Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Rp as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
split;[exact(conj Ok1 Ok2)|].
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Check.
destruct(anc_interval_dispatch start a out ev rec (n2w 64) bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
split;[exact Keys|split].
2:{ intros hp Hp addr A1 A2 _;unfold heap_ptr_at in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as <-;apply Wint;lia. }
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(Cls:kept_class ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:handler_outside ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:bank_apart a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;left;lia).
exact(anc_dispatch_cell start a out ev rec x bs (n2w 64) Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
- destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(block_key_address bs)+52<=scratchStart)by lia.
destruct(tload_hole_dispatch input ctxt s0 k a out ev rec kb(block_key_address bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_ & Keys & Wint).

split;[exact Keys|split].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(Kx:tload_keep kb(block_key_address bs)x)by(split;[right|left];lia).
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x Kx X8).
+ intros hp Hp addr A1 A2 A3.

unfold heap_ptr_at in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as <-.
assert(Kx:tload_keep kb(block_key_address bs)addr)by(split;[right|];lia).
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr Kx X8).
Qed.
End Qz2085.

Module Qz2086.
Import Base Classical.
Import words.
Import Qz1682 Qz1be6 Qz1aa2 Qz1af5.
Open Scope N_scope.
Lemma arithmetic_packet_checks(b:N):List.In b arith_bytes ->
division_dispatch_check(n2w b)=true /\priced_arithmetic_byte(n2w b)=true /\counter_route(n2w b)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;repeat split;reflexivity. Qed.
End Qz2086.

Module Qz2087.
Import Qz1f4d Qz200e Qz1fc6.
Import Qz205b.
Import Qz1b9.
Import Qzd52 Qz1374 Qz8b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz8b1 Qz1da Qz81 Qze3 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ac Qz1b0 Qz1b3 Qz55.
Import Parameters.
Import SourceSemantics.
Import Qz205d Qz3d1 Qz1be6 Qz188f Qz3b9 Qz23 Qz189a Qzf46.
Import Qz2c Qz4a.
Import Qz1a9 Qz18 Qz159.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1376 Qz205c Qzf64 Qz1682.
Import Qz1582 Qz1899 Qz205d Qz188a Qz1375 Qz1374 Qz15af.
Import Qz1aff Qz1aea Qz1ae9 Qz1b08 Qz1afc Qz1afa Qz1b4 Qz1b42 Qz189f Qz1893 Qz205f Qz2060 Qz1981.
Theorem tail_observed_step {F}(s t:state 64 F)ev rec tail root stack (op:word 8) bs pl rows n bo arr tx log buf address msg fence first lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
priced_stack_opcode op ->counter_route(w2w op)=true ->observed_equal s t ev rec ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->executing_stack_state s ev rec ->tail_full s tail ->
evaluate(frame_dispatch_call,s)=(None,t) ->
tail_separated s tail bs pl rows n bo arr tx log buf address msg fence first lo ->
tail_separated t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After Price Check Obs Fetch M N Exec Tl Run Sep p r I.
pose proof(Sep p r I)as Live.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Exec)as Low.
destruct(priced_dispatch_footprint s t ev rec hp op (or_introl Price)Fetch M Fr Low Gap(proj1 Exec) H Max Run)as(_ & K & W).
destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
assert(Hi:above_active_frame s t ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite frame_slot_offset in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(dispatch_counter_frame s t _ M Fetch Check Run)as J.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(packet_heap_step bs pl rows n bo arr tx log buf address msg fence first lo s t p hp hp Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
- constructor;[exact H|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- intros b len U;left;exact(parked_allocations_high s t ev p r Hi Fp Above (Tl p r I) b len U).
Qed.
Definition after_load_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->after_calldata_cases (dec_clock x)y j ->Head y).


Theorem load_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->
after_load_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc & b & Pc & Fetch & Bad)];[contradiction|].
destruct(classic(w2n b=53 \/w2n b=86 \/w2n b=87))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Loop:reached Qz1e.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd & Witness & Sep).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l & Xs) & _).
pose proof(CR ev rec tail Cs)as Cc.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(fetched_byte_agrees(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.

assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:reserved_chain en bs tx msg fence first((ev,rec)::tail))by exact(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
assert(Test:w2n byte=53 \/exists c,w2n byte=jump_byte c).
{ rewrite <-Eq;destruct Cases as[H|[H|H]];[now left|right;exists false;exact H|right;exists true;exact H]. }
assert(Price:priced_stack_opcode byte)by(unfold priced_stack_opcode;tauto).
assert(Key:counter_route(w2w byte)=true).
{ change(counter_route(n2w(w2n byte))=true);apply counter_route_tail;lia. }
assert(Post:reserved_chain u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u /\observed_equal en u ev rec).
{ change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in B0.
destruct Test as[D53|(c & Bc)].
- rewrite D53 in B0.
exact(conj(calldata_reserved input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site B0 Men Nest Xen Call Cen)
(conj(calldata_xinv input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call)
(proj2(calldata_frame_bank input ctxt s0 k en u ev rec D Site B0 Men Fr Gap(proj1 Xen)Call)))).
- rewrite Bc in B0.
exact(conj(jump_reserved c en u root stack ev rec tail l bs tx msg fence first B0 Men Nest Xen Call Cen)
(conj(jump_xinv c en u root stack ev rec tail l B0 Men Nest Xen Call)
(proj2(jump_frame_banks c en u ev rec B0 Men Fr Gap(proj1 Xen)Call)))). }
destruct Post as(Cu & Xu & Ob).
assert(MG:memory_globals y=memory_globals u)by exact(f_equal(@memory_globals _)End).
assert(Cy:reserved_chain y bs tx msg fence first((ev,rec)::tail))
by exact(reserved_chain_mg u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(xinv_data u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:observed_equal(dec_clock x)y ev rec)by(intros a A;change(memory(state_frame y)a=memory(dec_clock x)a);rewrite End;exact(Ob a A)).
split;[exact(reserved_unchanged_chain start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(preserve_driver_chains start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End
(owned_packet_priced en u bs tx msg fence first ev rec byte Price B0 Men Fr Gap L Call
(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness))). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(chain_determined y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(tail_separated_frame u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply(tail_observed_step en u ev rec tail root stack byte bs pl rows n bo arr tx log buf address msg fence first lo
Before After Price Key Ob B0 Men Nest(proj1 Xen)(proj1(proj2(proj1(proj2 Xen))))Call).
exact(tail_separated_frame(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs)).
Qed.
End Qz2087.

Module Qz2088.
Import Qz1f4d Qz200e Qz1fc6.
Import Qz8b7.
Import Qz205b.
Import Qz1b9.
Import Qzd52 Qz1374 Qz8b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz8b1 Qz1da Qz81 Qze3 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ac Qz1b0 Qz1b3 Qz55.
Import Parameters.
Import SourceSemantics.
Import Qz205d Qz3d1 Qz1be6 Qz188f Qz3b9 Qz23 Qz189a Qzf46.
Import Qz2c Qz4a.
Import Qz1a9 Qz18 Qz159.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qzf64 Qz1682.
Import Qz1899 Qz205d Qz1375 Qz1374.
Import Qz1aea Qz1afa Qz1b4 Qz1b42 Qz189f Qz1893 Qz205f Qz1981.
Import Qz2084 Qz2086 Qz2087 Qz1b6f Qz1af8 Qzf0d Qz1828 Qz152b.
Definition after_div_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->after_arith_cases (dec_clock x)y j ->Head y).


Theorem division_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->
after_div_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
after_load_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct Un as[Clean|(pc & b & Pc & Fetch & Bad & N86 & N87 & N53)];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct(in_dec N.eq_dec(w2n b)arith_bytes)as[Ar|NAr];
[|exact(Next x y j Past On Step Active Time Live Bx W(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj Bad(conj N86(conj N87(conj N53 NAr)))))))))) ].
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Loop:reached Qz1e.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd & Witness & Sep).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l & Xs) & _).
pose proof(CR ev rec tail Cs)as Cc.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(fetched_byte_agrees(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(arithmetic_packet_checks(w2n b)Ar)as(Ck & Pz & Check).
assert(Bn:eval en frame_opcode_fetch=Some(ValWord(n2w(w2n b))))by(change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:reserved_chain en bs tx msg fence first((ev,rec)::tail))by exact(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
destruct Witness as(Pw & Rp & Pfx & Pk).
assert(Rpe:runtime_tables_owning en bs tx msg fence first Pw)by exact(runtime_tables_heap_frame(dec_clock x)en bs tx msg fence first Pw Rp eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
pose proof(arith_reserved_witness input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(arith_xinv input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj2(arithmetic_frame_banks input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.

pose proof(executing_stack_floor en ev rec(proj1 Xen))as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k en D Site)as(bsg & ws & Bs & Ws & Fit).
pose proof Rpe as(hp & _ & _ & _ & H & A & Max & _ & _ & _ & _ & _ & Bslot & _).
rewrite Bslot in Bs;injection Bs as <-.
destruct(arith_interval_dispatch input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_ & Keys & Wint).
pose proof(dispatch_counter_frame en u _ Men Bn Check Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
assert(Top:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(Clear:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
{ change(w2n hp<=scratchStart)in Max;intros a Lo Hi;apply Wint;lia. }
assert(Owned:packet_prefix_owned u bs tx msg fence first).
{ exists Pw;split;[|exact(conj Pfx Pk)].
apply(arith_runtime en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx (N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hh;unfold heap_ptr_at in Hh,H;rewrite H in Hh;injection Hh as <-;exact Clear. }
assert(MG:memory_globals y=memory_globals u)by exact(f_equal(@memory_globals _)End).
assert(Cy:reserved_chain y bs tx msg fence first((ev,rec)::tail))
by exact(reserved_chain_mg u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(xinv_data u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:observed_equal(dec_clock x)y ev rec)by(intros a Cond;change(memory(state_frame y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(reserved_unchanged_chain start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(preserve_driver_chains start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(chain_determined y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(tail_separated_frame u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).

pose proof(tail_separated_frame(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(nested_records_above _ _ _ _ _ Nest parent prev I)as(Above & Fp).
assert(Hi:above_active_frame en u ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite frame_slot_offset in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp hp
(Earlier parent prev I) H Top A (conj(N.le_refl _)Max) Before After Dom Be).
- intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
- exact Clear.
- intros base len Alloc;left;exact(parked_allocations_high en u ev parent prev Hi Fp Above (proj1(proj2(proj1(proj2 Xen)))parent prev I) base len Alloc).
Qed.
End Qz2088.

Module Qz2089.
Import Qz1f4d Qz200e Qz1fc6.
Import Qz8b7.
Import Qz1b9.
Import Qzd52 Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3 Qzc Qz10 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz1be6 Qz23 Qzf46.
Import Qz2c.
Import Qz18 Qz159.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1682.
Import Qz1374.
Import Qz1b4 Qz189f Qz1893 Qz205f Qz1981.
Import Qz2084 Qz1af8.
Import Qz2085 Qz2082 Qz2088 Qz1b10 Qz1ab1 Qz1b71 Qz1b70 Qz1af5 Qz8f2 Qz670 Qzd65.
Theorem packet_lookup_handler input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=64 \/op=92) ->stable_handler start bs pl rows n bo arr tx log buf address msg fence first lo op.
Proof.
intros D start Before After Key Cases en u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(lookup_effects input ctxt s0 k en u ev rec op bs tx msg fence first D Site Cases Bn Men Fr Gap(proj1 Xen)Witness Call)
as(Order & Keys & Fields & Keep).
pose proof(dispatch_counter_frame en u _ Men Bn (lookup_counters op Cases) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Witness as(Pw & Rpe & Pfx & Pk).
assert(Ret:reserved_chain u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u /\observed_equal en u ev rec).
{ destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Ck.
assert(Pz:priced_arithmetic_byte(n2w 64)=true)by(vm_compute;reflexivity).
exact(conj(anc_reserved_witness input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)
(conj(anc_xinv input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)
(proj2(arithmetic_frame_banks input ctxt s0 k en u ev rec(n2w 64)D Site Pz Bn Men Fr Gap(proj1 Xen)Call)))).
- exact(conj(tload_reserved_witness input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Call Witness Cen)
(conj(tload_xinv input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Cen Call)
(proj2(tload_frame_bank input ctxt s0 k en u ev rec D Site Bn Men Fr Gap(proj1 Xen)Call)))). }
destruct Ret as(Cu & Xu & Ob).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(tload_runtime en u bs tx msg fence first Pw Pw Rpe Rpe Pfx Pk Order);
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|exact Fields|exact Keep].
- intros parent prev I Back Live.
pose proof Rpe as(hp & _ & _ & _ & H & A & Max & BT & TF & FM & MF & FH & _).
assert(Top:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
apply(packet_region_step en u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp hp
Live H Top A (conj(N.le_refl _)Max) Before After Dom Be).
+ intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+ exact Fields.
+ intros a Cell;apply(Keep hp H);unfold contained_word in Cell;lia.
+ intros b len a Low Hi Cell Apart.
assert(Reg:message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(block_key_address bs)64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
specialize(Apart _ _ Reg);apply(Keep hp H);unfold contained_word,segment_apart in *;lia.
+ intros b len Alloc;left;exact(Back b len Alloc).
Qed.

Definition after_lookup_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->after_tload_cases (dec_clock x)y j ->Head y).


Definition buffered_lookup_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->after_tload_cases (dec_clock x)y j ->Head y /\
(after_short_cases (dec_clock x)y j ->banked_buffer_head start y)).


Theorem lookup_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
reached Qz1e.entry_call start driver head ->
after_lookup_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
after_div_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After Key At Next x y j Past On Step Active Time Live Bx W Un.

destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc & b & Pc & Fetch & Bad & N86 & N87 & N53 & NAr)];[contradiction|].
destruct(classic(w2n b=64 \/w2n b=92))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
exact(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch
(packet_lookup_handler input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo _ D Before After Key Cases _)).
Qed.
End Qz2089.

Module Qz208a.
Import Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1682.
Import Qz1374.
Import Qz127b Qz63 Qz1899.
Import Qzd4 Qz1b1c Qz1b1b Qz1bb7 Qz1bb6 Qz189f Qz1981 Qz1893 Qz1a9 Qzd7b Qz6f5.
Import ListNotations.

Lemma store_counters wide:counter_route(n2w(memory_store_byte wide))=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.

(* Use precisely the non-saturation check available from prepared_store_for.
   This step does not rely on a global gas-potential induction. *)
Theorem packet_store_effects wide (en u:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first:
eval en frame_opcode_fetch=Some(ValWord(n2w(memory_store_byte wide))) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
reserved_chain en bs tx msg fence first((ev,rec)::tail) ->guest_arenas en ->
placed_frame_buffer en ev ->store_range_check(memory en)ev=true ->evaluate(frame_dispatch_call,en)=(None,u) ->
reserved_chain u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u /\observed_equal en u ev rec /\
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory u a=memory en a.
Proof.
intros Bn Men Nest Xen Cen Arena Buf Check Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(checked_store_fields en ev rec Fr(proj1(proj1 Xen))Buf Check)as(cur & gas & Lc & Gc & GM & Alc & Rfc).
pose proof(proj2(proj1(store_op_dispatch_bank wide en u ev rec cur gas Bn Men Fr Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call)))as Ob.
pose proof(executing_stack_floor en ev rec(proj1 Xen))as Low.
destruct wide.
- exact(conj(wide_store_reserved en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen)
(conj(wide_store_xinv en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call)
(conj Ob(proj2(wide_store_low_dispatch en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
- exact(conj(byte_store_reserved en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen)
(conj(byte_store_xinv en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call)
(conj Ob(proj2(byte_store_low_dispatch en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
Qed.
End Qz208a.

Module Qz208b.
Import Qz2084 Qz205b Qz8b7.
Import Qz1f4d Qz1fc6.
Import Qz1b9.
Import Qzd52 Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3 Qzc Qz10 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz1be6 Qz23 Qzf46.
Import Qz2c.
Import Qz18 Qz159.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1682.
Import Qz1374.
Import Qz1b4 Qz205f.
Import Qz2082.
Import Qz2089 Qz1b11 Qz1b0f Qz127b Qz63 Qz5f7 Qz5d5 Qz450 Qz189a Qz1b6f Qz205c Qz1899 Qz8b1 Qze3.
Import Qz208a Qz1bb7 Qz1bb6 Qz1b1b Qz189f Qz1981 Qz1893 Qz1a9 Qz1b0.

Import ListNotations.
Lemma mload_counters:counter_route(n2w 81)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma low_words_band {F}(en u:state 64 F)(bs hp:word 64) (P Q R S:Prop):
w2n hp<=scratchStart ->
(P /\Q /\R /\S /\forall a,w2n a+8<=scratchStart ->memory u a=memory en a) ->
(P /\Q /\R /\S /\forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
Proof.
intros Max(A & B & C & D & Low);refine(conj A(conj B(conj C(conj D _)))).
intros a _ Ha;apply Low;lia.
Qed.

(* Common footprint for dispatches which can extend frame memory but
   leave the heap, suspended frames and the journal in place. *)
Theorem packet_low_handler (start:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo en code:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
counter_route(n2w code)=true ->
(forall u root stack ev rec tail l,reached Qz1e.entry_call start frame_dispatch_call en ->
eval en frame_opcode_fetch=Some(ValWord(n2w code)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
packet_prefix_owned en bs tx msg fence first ->forall hp,heap_ptr_at en hp ->w2n hp<=scratchStart ->
evaluate(frame_dispatch_call,en)=(None,u) ->reserved_chain u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u /\observed_equal en u ev rec /\
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->
stable_handler_at start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Ck LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(dispatch_counter_frame en u _ Men Bn Ck Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Witness as(Pw & Rpe & Pfx & Pk).
pose proof Rpe as(hp & _ & _ & _ & H & A & Max & _).
destruct(LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call)as(Cu & Xu & Ob & Keys & Keep).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(arith_runtime en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx (N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hp a Lower Bound;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Keep a Lower Bound).
- intros parent prev I Back Live.
assert(Top:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp hp
Live H Top A (conj(N.le_refl _)Max) Before After Dom Be).
+ intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+ exact Keep.
+ intros b len Alloc;left;exact(Back b len Alloc).
Qed.

Theorem packet_memory_handler start bs pl rows n bo arr tx log buf address msg fence first lo en code:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas en ->(forall ev,active_child en ev ->placed_frame_buffer en ev) ->
(code=81 \/ exists wide,code=memory_store_byte wide /\
forall ev,active_child en ev ->store_range_check(memory en)ev=true) ->
stable_handler_at start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Arena BufAt Kind.
apply(packet_low_handler start bs pl rows n bo arr tx log buf address msg fence first lo en code Before After).
- destruct Kind as[->|(wide & -> & _)];[exact mload_counters|apply store_counters].
- intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(low_words_band en u bs hp _ _ _ _ Max).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(BufAt ev(proj1(proj1(proj1 Xen))))as Buf.
destruct Kind as[->|(wide & -> & Check)].
+ exact(conj(mload_reserved en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Buf Arena Call Cen)
(conj(mload_xinv en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Buf Arena Call)
(conj(proj2(mload_dispatch_bank en u ev rec Bn Men Fr Gap(proj1 Xen)Buf Arena Call))
(proj2(mload_low_dispatch en u ev rec Bn Men Fr(executing_stack_floor en ev rec(proj1 Xen))Gap(proj1(proj1 Xen))Buf Arena Call))))).
+ exact(packet_store_effects wide en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Arena Buf
(Check ev(proj1(proj1(proj1 Xen))))Call).
Qed.
Definition buffered_memory_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->Qz1be6.after_mload_cases (dec_clock x)y j ->
(cleanup_step(dec_clock x)y j \/forall wide,~prepared_store_for wide(dec_clock x)) ->Head y /\
(after_short_cases (dec_clock x)y j ->banked_buffer_head start y)).



Theorem mload_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->
buffered_memory_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
buffered_lookup_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean)(or_introl Clean))|].
destruct Un as[Clean|(pc & b & Pc & Fetch & Bad & N86 & N87 & N53 & NAr & N64 & N92)];[contradiction|].
destruct(classic(w2n b=81))as[Byte|Other].
2:{ destruct(classic(exists wide,prepared_store_for wide(dec_clock x)))as[(wide & Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W).
- right;exists pc,b;tauto.
- right;intros wide Ready;apply NoneReady;now exists wide. }
split.
- destruct Ready as((p & Pp & Fb) & Fields);rewrite Pc in Pp;injection Pp as <-.
assert(Code:w2n b=memory_store_byte wide).
{ unfold w2w in Fetch;rewrite Fb in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as Small;change(dimword 8)with 256 in Small.
change(dimword 64)with 18446744073709551616 in Eq;destruct wide;cbn[memory_store_byte]in Eq|-*;rewrite !N.mod_small in Eq by lia;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(packet_memory_handler start bs pl rows n bo arr tx log buf address msg fence first lo
(frame_call_state(before_selection(dec_clock x))pc)(w2n b) Before After Arena).
+ intros ev Act;exact(proj1(Fields ev Act)).
+ right;exists wide;split;[exact Code|intros ev Act;exact(proj2(Fields ev Act))].
- intros(((_ & B8) & B32) & _);destruct wide;[destruct B32|destruct B8];contradiction. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
split.
- apply(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
rewrite Byte.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(packet_memory_handler start bs pl rows n bo arr tx log buf address msg fence first lo (Qz1b0.frame_call_state(before_selection(dec_clock x))pc) 81 Before After Arena);[|now left].
intros ev Act;change(active_child x ev)in Act.
destruct Bx as(e & r & tail & root & stack & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Act;rewrite E in Act;injection Act as <-;exact Buf.
- intros((((_ & [Clean|NotLoad]) & _) & _) & _);[contradiction|].
exfalso;apply NotLoad;exists pc;split;[exact Pc|].
unfold w2w in Fetch;rewrite Byte in Fetch;exact Fetch.
Qed.
End Qz208b.

Module Qz208c.
Import Qz159 Qz205b.
Import Qz1f4d Qz1fc6.
Import Qz1b9.
Import Qzd52 Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3 Qzc Qz10 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz1be6 Qz23 Qzf46.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1682.
Import Qz1374.
Import Qz1b4 Qz205f.
Import Qz2082.
Import Qz127b Qz63 Qz5f7 Qz5d5 Qz450 Qz189a Qz1899 Qz8b1 Qze3.
Import Qz1bb7 Qz189f Qz1981 Qz1893 Qz1a9 Qz1b0.
Import ListNotations.

Import Qz208b Qz2083 Qz1ac2 Qz1b1e Qz2007 Qz189e Qzde Qz188a Qz8c.
Lemma output_counters rev:counter_route(n2w(output_byte rev))=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.

(* Observing the actual dispatch is enough to reconstruct the buffer chain,
   even when frame memory grew. *)
Lemma packet_low_iteration input ctxt s0 k lower head x y j pc (b:word 8) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->counter_route(n2w(w2n b))=true ->
(forall u,reached Qz1e.entry_call start frame_dispatch_call en ->
evaluate(frame_dispatch_call,en)=(None,u) ->mapped en ->guest_arenas en ->
forall ev rec,executing_stack_state en ev rec ->placed_frame_buffer en ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words en u ev rec /\placed_frame_buffer u ev) ->
(forall u root stack ev rec tail l,reached Qz1e.entry_call start frame_dispatch_call en ->
mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
packet_prefix_owned en bs tx msg fence first ->forall hp,heap_ptr_at en hp ->w2n hp<=scratchStart ->
placed_frame_buffer en ev ->guest_arenas en ->evaluate(frame_dispatch_call,en)=(None,u) ->
reserved_chain u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u /\observed_equal en u ev rec /\
(forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Check Bank Effects.
split;[|exact(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc Bank)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(packet_low_handler start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After Check).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(Effects u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max);[|exact Arena|exact Call].
destruct Bx as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(active_child x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold active_child in E,Act;rewrite E in Act;injection Act as <-;exact Buf.
Qed.
Definition buffered_output_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->Qz1be6.after_mload_cases (dec_clock x)y j ->
(cleanup_step(dec_clock x)y j \/forall wide,~prepared_store_for wide(dec_clock x)) ->
(cleanup_step(dec_clock x)y j \/forall rev,~output_fetch rev(dec_clock x)) ->Head y /\
(after_short_cases (dec_clock x)y j ->banked_buffer_head start y)).



Theorem output_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->
buffered_output_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
buffered_memory_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store.
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store(or_introl Clean))|].
destruct(classic(exists rev,output_fetch rev(dec_clock x)))as[(rev & pc & Pc & Fetch)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store);right;intros rev O;apply No;now exists rev. }
pose (b:=n2w(output_byte rev):word 8).
assert(Byte:w2n b=output_byte rev)by(destruct rev;reflexivity).
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Fb:eval en frame_opcode_fetch=Some(ValWord(w2w b)))by(unfold w2w;now rewrite Byte).
assert(Check:counter_route(n2w(w2n b))=true)by(rewrite Byte;apply output_counters).
refine(let R:=packet_low_iteration input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc Fb Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(output_dispatch_banks input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap L Buf Arena Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
apply(low_words_band en u bs hp _ _ _ _ Max).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exact(conj(output_reserved input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call Cen)
(conj(output_xinv input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call)
(conj(proj2(output_dispatch_bank input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Call))
(proj2(output_low_dispatch input ctxt s0 k en u rev ev rec D Site Fetch Men Fr(executing_stack_floor en ev rec(proj1 Xen))Gap(proj1 Xen)Buf Arena Call))))).
Qed.
End Qz208c.

Module Qz208d.
Import Qz1f4d Qz1fc6.
Import Qz1b9.
Import Qzd52 Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3 Qzc Qz10 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz1be6 Qz23 Qzf46.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1682.
Import Qz1374.
Import Qz1b4 Qz205f.
Import Qz5d5 Qz450 Qz1899.
Import Qz1bb7 Qz1a9 Qz1b0.
Import ListNotations.

Import Qz8c.
Import Qz208c BBCopy Qz1b25 Qz1bbe Qz2009 Qz200a Qz2065 Qz200b Qz1be4 Qz1be5 Qz44f.
Lemma copy_counters code:List.In code[55;57;62;94;32] ->counter_route(n2w code)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.

Definition packet_copy_ready {F}(s:state 64 F) (code:N):=
(List.In code[55;57;62;94] /\copy_ready s) \/code=32.
Definition buffered_copy_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->Qz1be6.after_mload_cases (dec_clock x)y j ->
(cleanup_step(dec_clock x)y j \/forall wide,~prepared_store_for wide(dec_clock x)) ->
(cleanup_step(dec_clock x)y j \/forall rev,~output_fetch rev(dec_clock x)) ->
(cleanup_step(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~packet_copy_ready(dec_clock x)(w2n b)) ->Head y /\
(after_short_cases (dec_clock x)y j ->banked_buffer_head start y)).



Theorem copy_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->
buffered_copy_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
buffered_output_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Floor Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out.
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
packet_copy_ready(dec_clock x)(w2n b)))as[(pc & b & Pc & Fetch & Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out);right;intros pc b Pc Fetch R;apply NoneReady;exists pc,b;tauto. }
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Check:counter_route(n2w(w2n b))=true)by(apply copy_counters;unfold packet_copy_ready in Ready;cbn[List.In]in Ready|-*;intuition congruence).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base guestAst _ s0 D)as Base.
refine(let R:=packet_low_iteration input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc Fetch Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
unfold w2w in Fetch;pose proof(executing_stack_floor en ev rec L)as Low.
destruct Ready as[(Mem & Rdy)|Eq].
+ destruct(copy_cells en ev Buf Arena(Rdy ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite <-E in Fetch.
* exact(copy_dispatch_banks input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
* exact(copy_dispatch_banks input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
* exact(rdc_dispatch_banks input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
* exact(mcopy_dispatch_banks input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low L Buf Arena Lc Gc Gc2 Alc Rfc Call).
+ rewrite Eq in Fetch;exact(keccak_dispatch_banks input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low L Buf Arena
(keccak_ready_at_dispatch start en M Base Site)Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor en ev rec(proj1 Xen))as Low.
unfold w2w in Fetch;destruct Ready as[(Mem & Rdy)|Eq].
+ destruct(copy_cells en ev Buf Arena(Rdy ev(proj1(proj1(proj1 Xen)))))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite <-E in Fetch.
* pose proof(copy_reserved input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(copy_xinv input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(copy_dispatch_banks input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(copy_low_dispatch input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys & Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
* pose proof(copy_reserved input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(copy_xinv input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(copy_dispatch_banks input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(copy_low_dispatch input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys & Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
* pose proof(rdc_reserved input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(rdc_xinv input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(rdc_dispatch_banks input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(rdc_low_dispatch input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys & Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
* pose proof(mcopy_reserved input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(mcopy_xinv input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(mcopy_dispatch_banks input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(mcopy_low_dispatch input ctxt s0 k en u ev rec hp _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Lc Gc Gc2 Alc Rfc Call))as(Keys & Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
+ rewrite Eq in Fetch.
pose proof(keccak_ready_at_dispatch start en M Base Site)as Rdy.
destruct Witness as(Pw & Rpe & Pfx & Pk).
pose proof(keccak_reserved_witness input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(keccak_xinv input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call)as Xu.
pose proof(proj2(keccak_dispatch_bank input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Rdy Call))as Ob.
destruct(proj2(keccak_low_dispatch input ctxt s0 k en u ev rec hp D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Rdy Call))as(Keys & Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a Start End;apply Keep;lia.
Qed.
End Qz208d.

Module Qz208e.
Import Qz136c Qzf0d.
Import Qz159.
Import Qz1f4d Qz1fc6.
Import Qz1b9.
Import Qzd52 Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3 Qzc Qz10 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz1be6 Qz23 Qzf46.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1374.
Import Qz1b4 Qz205f.
Import Qz2082.
Import Qz5d5 Qz1899 Qz8b1.
Import Qz1bb7 Qz189f Qz1981 Qz1a9 Qz1b0.
Import ListNotations.

Import Qz2083 Qz189e Qzde Qz8c.
Import Qz1cfd Qz15ac Qz1fc5 Qz1b08 Qz1b10 Qz1867 Qz1376 Qz188c Qz1375 Qz1576 Qz8b1 Qzd4 Qz159 Qz205c Qz1828 Qz4a Qz18 Qz3c9 Qz15af.
Lemma operand_header ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->(i=8 \/ i=88 \/ i=136 \/ i=232) ->
operand_untouched ev(ev+n2w i)%w /\handler_outside ev rec(ev+n2w i)%w.
Proof.
intros(_ & Roof & _) Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
- rewrite Off by lia;lia.
- intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem short_packet_handler start bs pl rows n bo arr tx log buf address msg fence first lo en (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(early_dispatch_exit en op \/short_stack_at en op) ->
stable_handler_at start bs pl rows n bo arr tx log buf address msg fence first lo (w2n op) en.
Proof.
intros Before After Short out root stack ev rec tail l Site Fetch M N Live C Witness Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(executing_stack_floor en ev rec Sx)as Low.
destruct Witness as(Pw & Rt & Prefix).
pose proof Rt as(hp & _ & _ & _ & Hp & Al & Hi & _).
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
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
assert(Own:forall a,owned_packet_cell en ev a ->memory out a=memory en a).
{ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(anc_active_cell ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite frame_slot_offset in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
{ intros a X;apply Obs;split;[right;exact X|].
intro Ex;subst a;rewrite frame_slot_offset in X by(pose proof(w2n_lt ev);lia);lia. }
assert(Khp:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr"))by(apply Keys;vm_compute;tauto).
assert(Banks:xinv ev rec tail l out).
{ split;[exact Wo|split].
- apply(packet_state_precise en out root stack ev rec tail hp N Ps Hp Dom);[|exact Own|exact High|].
+ intros low(h & H & Bd);exists h;rewrite Khp;exact(conj H Bd).
+ intros p r b len I Rs a Cell.
destruct(reserved_allocated en p r b len a(full_pair en p r(Tl p r I))Rs Cell)as(h & H & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;apply W;lia.
- split;[intros b c B Cap;rewrite Fields in B,Cap by auto;exact(Pl b c B Cap)|rewrite Fields by auto;exact L88]. }
assert(Tables:forall owns,runtime_tables_owning en bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns).
{ intros owns R;exact(runtime_tables_heap_frame en out bs tx msg fence first owns R Dom Be Keys W). }
refine(conj _(conj(ex_intro _ l Banks)(conj Obs(conj (ex_intro _ Pw(conj(Tables Pw Rt)Prefix)) _)))).
- destruct C as(owns & T & Res);exists owns;split;[exact(Tables owns T)|].
intros p r[E|I]b len Seg.
+ injection E as E1 E2;subst p r;apply(Res ev rec(or_introl eq_refl)b len);exact(relocated_back en out ev rec b len Act Own Seg).
+ destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof(full_pair en p r(Tl p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
apply(Res p r(or_intror I)b len);apply(relocated_back_five en out p tab' b len Q136);[|intros i Ii|exact Seg].
* apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros parent prev I Back Packet.
apply(packet_heap_step bs pl rows n bo arr tx log buf address msg fence first lo en out parent hp hp Packet);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Khp;exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|intros a Bound;apply W;lia].
+ intros b len Alloc;left;exact(Back b len Alloc).
Qed.

Import Qz208d.
Definition buffered_short_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->Qz1be6.after_mload_cases (dec_clock x)y j ->
(cleanup_step(dec_clock x)y j \/forall wide,~prepared_store_for wide(dec_clock x)) ->
(cleanup_step(dec_clock x)y j \/forall rev,~output_fetch rev(dec_clock x)) ->
(cleanup_step(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~packet_copy_ready(dec_clock x)(w2n b)) ->
(cleanup_step(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b /\ ~short_stack_at(dec_clock x)b) ->Head y /\
(after_short_cases (dec_clock x)y j ->banked_buffer_head start y)).



Theorem short_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->
buffered_short_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
buffered_copy_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy.
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
(early_dispatch_exit(dec_clock x)b \/short_stack_at(dec_clock x)b)))as[(pc & b & Pc & Fetch & Case)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy);right;intros pc b Pc Fetch.
split;intro E;apply No;exists pc,b;tauto. }
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
split.
- exact(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch
(short_packet_handler start bs pl rows n bo arr tx log buf address msg fence first lo en b Before After Case)).
- intros(_ & Alt);destruct Case as[E|S].
+ apply(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(conj(early_bank en u ev rec b E Fetch Men Fr Gap L Call)(early_buffer en u ev rec b E Fetch Men Fr Gap L Buf Call)).
+ exfalso;destruct Alt as[Cl|Bad];[contradiction|apply Bad;exists pc,b;tauto].
Qed.
End Qz208e.

Module Qz208f.
Import Qz1f4d Qz1fc6.
Import Qz1b9.
Import Qzd52 Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3 Qzc Qz10 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz1be6 Qz23 Qzf46.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1374.
Import Qz1b4 Qz205f.
Import Qz2082.
Import Qz1899.
Import Qz1a9 Qz1b0.
Import ListNotations.


Import Qz15ac Qz18 Qz15af.
Import Qz1682 Qz208e Qz208b Qz1c5f Qz1c5e Qz1af8 Qz152b Qz1b72 Qz1b0 Qz8c.
Lemma late_arithmetic_counters op:List.In op arith2_bytes ->counter_route(n2w op)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.

Theorem late_arithmetic_step input ctxt s0 k head x y j pc (b:word 8) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->List.In(w2n b)arith2_bytes ->
Head y /\(after_short_cases(dec_clock x)y j ->banked_buffer_head start y).
Proof.
intros D start Before After At Past On Step Head Live W NC Pc en Fetch Byte.
split.
2:{ intros(((([Cl|(_ & NA)] & _) & _) & _) & _);[contradiction|].
exfalso;apply NA;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
destruct Byte as[<-|[<-|[]]];cbn;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
apply(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(packet_low_handler start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After(late_arithmetic_counters _ Byte)).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
destruct(arith2_byte_checks _ Byte)as(Ck & Pz).
destruct Witness as(Pw & Rpe & Pfx & Pk).
pose proof(arith_reserved_witness2 input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(arith_xinv2 input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj2(arithmetic_frame_banks input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.
pose proof(executing_stack_floor en ev rec(proj1 Xen))as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k en D Site)as(bsg & ws & Bs & Ws & Fit).
pose proof Rpe as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & _).
rewrite Bslot in Bs;injection Bs as <-.
destruct(arith_interval_dispatch2 input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_ & Keys & Wint).
refine(conj Cu(conj Xu(conj Ob(conj _ _)))).
- intros key I;apply Keys;apply in_or_app;left;exact I.
- intros a Lo Hi;apply Wint;lia.
Qed.

Import Qz1ff1 BBCopy Qz1b1b Qz1bb6.
(* The packet proof has three kinds of steps left: cleanup, a store/copy
   without local readiness, or a writer in the following reflected list. *)
Definition packet_writers:list N:=[49;59;60;63;71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Definition packet_ranges:list N:=[55;57;62;82;83;94].
Lemma packet_partition n:List.In n funded_residual_bytes ->
List.In n packet_writers \/ List.In n packet_ranges \/ n=32 \/ n=243 \/ n=253.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(packet_writers++packet_ranges++[32;243;253]))funded_residual_bytes=true).
{ rewrite funded_residual_bytes_checked;vm_compute;reflexivity. }
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v & In & Eq);apply N.eqb_eq in Eq;subst v.
apply in_app_iff in In as[W|R];[now left|right].
apply in_app_iff in R as[C|[E|[E|[E|[]]]]];[now left|right;now left|right;right;now left|right;right;now right].
Qed.

Import Qz6f5 Qz8b1.
(* Copies need a funded gas word. A store needs only a nonsaturated one. *)
Definition packet_range_failure {F}(s:state 64 F) code:=
exists ev,active_child s ev /\
(w2n(load_table(memory s)ev 32) mod 32<>0 \/
(List.In code [82;83] /\18446744073709551615<=w2n(load_table(memory s)ev 64)) \/
(List.In code [55;57;62;94] /\200000000<w2n(load_table(memory s)ev 64))).

Definition packet_pending {F}(s t:state 64 F) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
(List.In(w2n b)packet_writers \/List.In(w2n b)packet_ranges /\packet_range_failure s(w2n b))).

Definition packet_writer_steps {F}(start head:state 64 F) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->packet_pending (dec_clock x)y j ->
Head y /\banked_buffer_head start y).

Theorem residual_packet_steps input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start driver head ->
packet_writer_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->
buffered_short_steps start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy Short.
assert(Rest:packet_pending(dec_clock x)y j ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y /\
(after_short_cases(dec_clock x)y j ->banked_buffer_head start y)).
{ intro R;destruct(Next x y j Past On Step Active Time Live Bx W R);auto. }
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
destruct Un as[Cl|(pc & b & Pc & Fetch & Bad & N86 & N87 & N53 & NAr & N64 & N92 & N81)];[contradiction|].
destruct(in_dec N.eq_dec(w2n b)arith2_bytes)as[Ar|NAr2].
{ exact(late_arithmetic_step input ctxt s0 k head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
D Before After At Past On Step Live W NC Pc Fetch Ar). }
destruct Short as[Cl|Sh];[contradiction|];destruct(Sh pc b Pc Fetch)as(NE & NS).
destruct Copy as[Cl|Cp];[contradiction|];specialize(Cp pc b Pc Fetch).
destruct Out as[Cl|Out];[contradiction|];destruct Store as[Cl|Store];[contradiction|].
apply Rest;right;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]]].
assert(In:List.In(w2n b)funded_residual_bytes).
{ apply filter_In;split.
- apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in *;lia|].
now rewrite N2Nat.id,Bad.
- assert(A:existsb(N.eqb(w2n b))buffer_or_arithmetic_bytes=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply existsb_exists in E as(v & I & Eq);apply N.eqb_eq in Eq;subst v.
clear - I N92 N53 N64 NAr NAr2;unfold buffer_or_arithmetic_bytes in I;unfold arith_bytes in NAr;unfold arith2_bytes in NAr2;cbn[List.In]in I,NAr,NAr2;intuition congruence. }
apply N.eqb_neq in N86,N87,N81;unfold residual_byte_test;now rewrite N86,N87,A,N81. }
unfold w2w in Fetch.
destruct(packet_partition _ In)as[I|[R|[K|[Ret|Rev]]]].
- now left.
- right;split;[exact R|].
destruct Bx as(ev & rec & _ & _ & _ & L0 & _ & _ & _ & _ & Buf0 & _).
assert(Ev:active_child(dec_clock x)ev)by exact(proj1(proj1 L0)).
exists ev;split;[exact Ev|].
destruct(N.eq_dec (w2n(load_table(memory(dec_clock x))ev 32) mod 32)0)as[A|A];[right|now left].
assert(Prep:forall wide,w2n b=memory_store_byte wide ->
18446744073709551615<=w2n(load_table(memory(dec_clock x))ev 64)).
{ intros wide Code;apply N.nlt_ge;intro Low;apply(Store wide);split.
- exists pc;split;[exact Pc|now rewrite Code in Fetch].
- intros e Act;unfold active_child in Act,Ev;rewrite Ev in Act;injection Act as <-.
split;[exact Buf0|unfold store_range_check;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.ltb_lt]]. }
destruct(N.eq_dec(w2n b)82)as[X|X];[left;split;[left;auto|exact(Prep true X)]|].
destruct(N.eq_dec(w2n b)83)as[Y|Y];[left;split;[right;left;auto|exact(Prep false Y)]|].
assert(CopyByte:List.In(w2n b)[55;57;62;94]).
{ clear - R X Y;unfold packet_ranges in R;cbn[List.In]in R|-*;intuition congruence. }
right;split;[exact CopyByte|apply N.nle_gt;intro G].
apply Cp;left;split;[exact CopyByte|].
intros e Act;unfold active_child in Act,Ev;rewrite Ev in Act;injection Act as <-.
unfold copy_range_check;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.leb_le].
- exfalso;apply Cp;now right.
- exfalso;apply(Out false);exists pc;split;[exact Pc|rewrite Ret in Fetch;exact Fetch].
- exfalso;apply(Out true);exists pc;split;[exact Pc|rewrite Rev in Fetch;exact Fetch].
Qed.
End Qz208f.

Module Qz2090.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qz15af.
Import Qz208f Qz1aa3 Qz1c5f Qz1ba8 Qz189e Qzf2e Qzf0a Qz1594 Qz1582 Qz1ff1.
Import ListNotations.
Definition read_arithmetic (op:word 8):=List.In(w2n op)arithmetic_warm_bytes \/List.In(w2n op)arith2_bytes.

Definition read_excluded:list N:=[53;64;86;87;92]++arithmetic_warm_bytes++arith2_bytes.
Definition read_bytes:=List.filter(fun n=>negb(existsb(N.eqb n)read_excluded))remaining_bank_bytes.
Import Qz2c.
Lemma byte_member (op:word 8):List.In (N.to_nat(w2n op)) opcode_bytes.
Proof. apply List.in_seq;pose proof(w2n_lt op)as Small;change(dimword 8)with 256 in Small;lia. Qed.
Local Opaque opcode_bytes.
Lemma read_bytes_checked:forall n,List.In n read_bytes ->n=81 \/List.In n funded_residual_bytes.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(81::funded_residual_bytes))read_bytes=true).
{ unfold read_bytes;rewrite remaining_bank_bytes_checked,funded_residual_bytes_checked;vm_compute;reflexivity. }
intros n I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v & In & Eq);apply N.eqb_eq in Eq;subst v.
destruct(List.in_inv In)as[H|H];[left;now symmetry|now right].
Qed.

Definition read_case (n:N):Prop:=
List.In n packet_writers \/List.In n packet_ranges \/n=81 \/n=32 \/n=243 \/n=253.

Lemma filter_member {A} (f:A->bool) x xs:List.In x xs ->f x=true ->List.In x (List.filter f xs).
Proof. intros I E;apply filter_In;auto. Qed.
Lemma mapped_member {A B} (f:A->B) x xs y:f y=x ->List.In y xs ->List.In x (List.map f xs).
Proof. intros <- I;now apply in_map. Qed.

Theorem pending_read_byte {F}(s:state 64 F)(op:word 8):
~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~priced_stack_at s op ->read_case(w2n op).
Proof.
intros No B T Price.
assert(Unpriced:~priced_stack_opcode op)by(intro P;apply Price;now left).
assert(Bad:extended_bank_byte(w2n op)=false).
{ destruct(extended_bank_byte _)eqn:E;[|reflexivity].
exfalso;apply Unpriced;unfold extended_bank_byte,swap_byte_check,placed_byte_check in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E;repeat rewrite andb_true_iff in E;repeat rewrite N.leb_le in E.
destruct E as[[A|A]|[Sw|[Push|Static]]];unfold priced_stack_opcode.
- right;right;right;right;right;exists false;exact A.
- right;right;right;right;right;exists true;exact A.
- right;right;now left.
- right;now left.
- now left. }
assert(In:List.In(w2n op)read_bytes).
{ refine(filter_member (fun n=>negb(existsb(N.eqb n)read_excluded)) (w2n op) remaining_bank_bytes _ _).
- unfold remaining_bank_bytes;refine(mapped_member N.of_nat (w2n op) (List.filter(fun i=>negb(extended_bank_byte(N.of_nat i)))opcode_bytes)
(N.to_nat(w2n op)) (N2Nat.id _) _).
refine(filter_member (fun i=>negb(extended_bank_byte(N.of_nat i))) (N.to_nat(w2n op)) opcode_bytes _ _);[exact(byte_member op)|].
now rewrite N2Nat.id,Bad.
- apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v & Iv & Eq);apply N.eqb_eq in Eq;subst v;exfalso.
unfold read_excluded in Iv;apply in_app_iff in Iv as[Bytes|Ar].
+ destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];try congruence;apply Unpriced;right;right;right.
* now left.
* right;left;exists false;now symmetry.
* right;left;exists true;now symmetry.
+ apply No;now apply in_app_iff in Ar. }
destruct(read_bytes_checked _ In)as[H|H];[right;right;now left|].
destruct(packet_partition _ H)as[A|[A|A]];[now left|right;now left|right;right;now right].
Qed.
End Qz2090.

Module Qz2091.
Import Qz2080 Qz2081.
Import Qze3.
Import Qz3b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz8b1 Qz1da Qz81 Qz1b3 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a9 Qz1b3.
Import Parameters.
Import Qz133c.
Import Qz130e Qz12fe.
Import Qz1742 Qz1a9.
Import Qz15af.


Import Qz2064 Qz1b6f Qz1c5e Qz1c5f Qz1aa3 Qz152b Qz1c74 Qz159 Qz1576 Qz207f Qz1aae Qz1aa2.
Import SourceSemantics.
Import Qz2090.
Section Arithmetic.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition read_remaining (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->read_origin head a b ->RH a ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->read_case(w2n op) ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->read_case(w2n op) ->W b)).


Lemma arithmetic_reads input ctxt s0 k s t op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->RH s ->evaluate(frame_dispatch_call,s)=(None,t) ->RH t.
Proof.
intros D start Site Check Fetch (I & Warm) Call.
split.
- destruct Warm as(ev & rec & a & b & Fr & Lo & Gap & St & Tables & _).
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(block & ws & B & Wk & Fit).
pose proof Tables as(hp & old & fresh & warm & H & Al & Max & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
assert(Keep:(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+ exact(proj2(arith_interval_dispatch input ctxt s0 k s t ev rec _ ws D Site
(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C) Fetch Fr Lo Gap St Wk Call)).
+ exact(proj2(arith_interval_dispatch2 input ctxt s0 k s t ev rec _ ws D Site
(proj1(arith2_byte_checks _ C)) Fetch Fr Lo Gap St Wk Call)). }
destruct Keep as(Keys & Mem).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
apply(lookup_handles_interval s t bs pl rows n bo arr tx log builder msg fence first hp hp I H).
+ unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H.
+ exact Al.
+ exact(conj(N.le_refl _)Max).
+ apply Keys;cbn;auto.
+ apply Keys;cbn;auto.
+ exact Dom.
+ exact Byte.
+ intros p A Z;apply Mem;change(w2n hp<=scratchStart)in Max;lia.
- destruct Check as[C|[C|[C|[]]]].
+ exact(initialized_arithmetic_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site C Fetch Warm Call).
+ exact(Qz207f.leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site (eq_sym C) Fetch Warm Call).
+ exact(Qz207f.leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site (eq_sym C) Fetch Warm Call).
Qed.

Theorem remaining_reads input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->read_remaining head lower ->
read_steps bs pl rows n bo arr tx log builder msg fence first head lower.
Proof.
intros D start Root (Finish & Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(read_arithmetic op))as[Ar|No].
- destruct(arithmetic_reads input ctxt s0 k a b op D Site Ar Fetch Live Run)as(I & A).
split;intros;assumption.
- destruct(Other a b op At Fetch Run Time Origin Live)as(Index & Next).
destruct(N.eq_dec (w2n op)64)as[H|N64].
+ split.
* intros;refine(blockhash_read_handles input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _ (proj1 Live) (proj2 Live) Run).
unfold w2w in Fetch;now rewrite H in Fetch.
* intros;exact(Qz207f.leaf64 input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch (proj2 Live) Run).
+ destruct(N.eq_dec (w2n op)92)as[H|N92].
* split.
-- intros;refine(tload_read_handles input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _ (proj1 Live) (proj2 Live) Run).
unfold w2w in Fetch;now rewrite H in Fetch.
-- intros;exact(initialized_tload_warm input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch (proj2 Live) Run).
* split.
-- intros NI NP;exact(Index No N64 N92 NI NP (pending_read_byte a op No N64 N92 NP)).
-- intros Ib NW NP;exact(Next Ib No N64 N92 NW NP (pending_read_byte a op No N64 N92 NP)).
Qed.
End Arithmetic.
End Qz2091.

Module Qz2092.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2064 Qz2091 Qz205f Qz208f Qz133e Qz1f4d Qz8b7 Qz1b4 Qzf Qz1da Qz189a Qz31b Qzf46 Qz2e5.
Open Scope N_scope.

Import Qz6f6 Qz1874 Qz3b9 Qz3ce Qz3cb Qz1b3 Qz2ac Qz8b1 Qzd7b Qzfb0 Qzd4 Qz6f5 BBCopy Qz1bb6 Qz54.
Local Opaque evaluate guestAst.

(* Include the suspended frames in both the gas and alignment invariants.
   A child can restore a different active memory length on return. *)
Definition metered_frame {F}(s:state 64 F) base credit:Prop:=
gas_potential s credit /\exists ev rec,active_child s ev /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
len_aligned s ev /\chain_aligned s base rec ev /\
gas_cell s base 16=panSem.Word(n2w 0).

Definition metered_head {F}(s:state 64 F):Prop:=
exists base credit,metered_frame s base credit /\credit<=30000002.

Lemma meter_initial {F}(head:state 64 F):
(exists n,reflected_potential 1 head=Some n /\n<=30000002) ->
(forall ev,active_child head ev ->len_aligned head ev) ->
metered_head(initial_frames head).
Proof.
intros(n & Pot & Limit) Al.
destruct(singleton_meter_structure head n Pot)as(ev & rec & E & C & Kind).
assert(G:gas_potential head n)by(apply reflected_potential_exact;exists 1%nat;exact Pot).
exists rec,n;split;[split;[exact(potential_memory head (initial_frames head)n eq_refl eq_refl G)|]|exact Limit].
exists ev,rec;split;[exact E|split;[exact C|split;[exact(Al ev E)|split;[constructor|exact Kind]]]].
Qed.

Definition meter_advances {F}(x y:state 64 F):Prop:=
forall base credit,metered_frame x base credit ->credit<=30000002 ->
exists next,metered_frame y base next /\next<=credit.

Definition meter_steps {F}(head:state 64 F) cut:Prop:=
forall x y,driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->meter_advances x y.

Lemma meter_past {F}(head:state 64 F) cut:
metered_head(initial_frames head) ->meter_steps head cut ->
forall x,driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->metered_head x.
Proof.
intros Entry Next x Past;induction Past as[|x y Past IH On Step];[intros;exact Entry|].
intros Active Time.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
destruct(IH On ltac:(lia))as(base & n & Live & Limit).
destruct(Next x y Past On Step Active Time base n Live Limit)as(m & P & Bound).
exists base,m;split;[exact P|lia].
Qed.

Lemma meter_ranges {F}(x s:state 64 F):
metered_head x ->state_frame s=state_frame x ->
copy_ready s /\(forall ev,active_child s ev ->store_range_check(memory s)ev=true) /\
(forall op,~packet_range_failure s op).
Proof.
intros(base & credit & (Gas & ev & rec & Act & C & Al & _) & Limit) Frame.
destruct(potential_head x credit Gas)as(e & rc & tail & E & R & _ & Weight).
unfold active_child in Act;rewrite Act in E;injection E as <-.
assert(Cap:w2n(load_table(memory x)ev 64)<=30000002).
{ assert(L:cell_nat x ev 64<=credit).
{ rewrite Weight;change(cell_nat x ev 64<=cell_nat x ev 64+cell_nat x ev 192+1+runnable_bit x ev rc+chain_weight x tail);lia. }
unfold cell_nat in L;rewrite load_cell_word in L;change(w2n(load_table(memory x)ev 64)<=credit)in L;lia. }
assert(Actual:forall v,active_child s v ->v=ev).
{ intros v A;unfold active_child in A;rewrite(f_equal (@globals 64 _)Frame:globals s=globals x),Act in A;now injection A. }
assert(Mem:memory s=memory x)by exact(f_equal (@memory 64 _)Frame).
assert(Len:w2n(load_table(memory x)ev 32)mod 32=0).
{ destruct Al as(w & Word & Al);rewrite load_cell_word in Word;injection Word as <-;exact Al. }
split;[|split].
- intros v A;rewrite(Actual v A),Mem;unfold copy_range_check;apply andb_true_iff;split;[now apply N.eqb_eq|apply N.leb_le;lia].
- intros v A;rewrite(Actual v A),Mem;apply funded_store_range;[exact Al|lia].
- intros op(v & A & Bad);rewrite(Actual v A),Mem in Bad;intuition lia.
Qed.
End Qz2092.

Module Qz2093.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz8b1 Qz81 Qz2092 Qz3b9 Qzfb0 Qzd4 Qz1892 Qz89d Qz86a Qz2c2 Qz3d2 Qz1891 Qz741 Qz74a Qz749 Qz759 Qz1bd Qz1b3 Qz1b4 Qzf46 Qz1da Qz189a Qz1f4d Qz18 Qz1e Qze3 Qz63 Qz5f7 Qz5d5 Qz54 Qz2ac Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition aligned_at {F}(s:state 64 F) base:Prop:=
exists ev rec,active_child s ev /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
len_aligned s ev /\chain_aligned s base rec ev /\gas_cell s base 16=panSem.Word(n2w 0).

(* A non-increasing bound suffices for address ranges. Only demand a
   separate gas proof on events outside the reflected debit classes. *)
Definition uncovered_debit {F}(x y:state 64 F) credit:Prop:=
forall e,event_step(dec_clock x)y e ->needs_transition_proof e ->
push_event e=false ->immediate_event e=false ->
exists next,gas_potential y next /\next<=credit.

Lemma banked_debit {F}(start x y:state 64 F) credit:
mapped x ->guest_arenas x ->banked_buffer_head start x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->gas_potential x credit ->
uncovered_debit x y credit ->exists next,gas_potential y next /\next<=credit.
Proof.
intros M Arena (ev & rec & tail & root & stack & Stack & Nest & Ch & _) Run Gas Other.
assert(Head:executing_allocated_head x)by(exists ev,rec,tail,root,stack;auto).
assert(Geo:frame_chain_layout x).
{ intros a b rest Current;destruct(current_inputs _ _ _ _ Current)as(d & I).
apply located_frame_exact;exact(proj1(executing_allocated_checks x d a b rest Head I)). }
assert(Operands:active_operands x).
{ intros a b rest Current;destruct(current_inputs _ _ _ _ Current)as(d & I).
destruct Arena as(hp & fp & sp & Ptr & Order).
exact(stack_check_sound x a b rest hp fp sp Ptr Order
(proj2(proj2(executing_allocated_checks x d a b rest Head I)hp fp sp Ptr))). }
destruct(classical_dec(exists next,gas_potential y next /\next<=credit))as[Done|No];[exact Done|].
destruct(local_frame_debit x y credit M (proj1(proj2(proj2(proj1 Stack)))) Geo
(fun _ _ _=>Operands) (fun _ _ _=>conj Operands Arena)
(fun e E Need Push Imm _=>False_rect _ (No(Other e E Need Push Imm))) Run Gas)as(m & P & Bound).
exists m;split;[exact P|lia].
Qed.

Definition local_meter_steps {F}(start head:state 64 F) cut:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
aligned_at y base /\uncovered_debit x y credit.

Theorem local_meter_sound {F}(start head:state 64 F) lower cut:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->banked_buffer_head start x) ->
local_meter_steps start head cut ->meter_steps head cut.
Proof.
intros M B Root U P Le Earlier Steps x y Prefix On Run Next Time base credit Live Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(consumer_arenas start x frame_loop lower M B U P eq_refl At ltac:(lia))as Ar.
pose proof(Earlier x Prefix On ltac:(lia))as Head.
destruct(Steps x y Prefix On Run Next Time Head Ar base credit Live Cap)as(Al & Other).
destruct(banked_debit start x y credit (path_mapped _ _ _ _ M At) Ar Head Run (proj1 Live) Other)as(m & Gas & Bound).
exists m;exact(conj(conj Gas Al)Bound).
Qed.
End Qz2093.

Module Qz2094.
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
Import Qz165e Qz1b1d Qz1af7 Qz1ac0 Qzd4 Qz3 Qz1b25 Qzfcc Qz1 Qz188a Qzf98 Qzd7b Qz4a Qzde Qz127b Qz1abc Qz477 Qz1adc Qz18 Qz1ae4 Qz1bbe Qz1bbb Qz1ae5 Qz1aee Qz9d Qze89 Qz2c Qze6a Qz1b1e Qz2ac Qz31e Qz81 Qz479 Qz55 Qz6f5 Qze3 Qz5 Qz1e Qz12c1 Qz4b5 Qz1b16 Qz1b1c Qz159 Qz173 Qz49 Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

(* Strengthen the copy rules with the reached expansion site and the
   distinction between gas charges and gas-neutral stack operations. *)
Lemma metered_copy_rule {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop) o:
checked_extra_effects mark(effect_function copy_bnd 5)body=true ->
panSem.code start=guest_table ->reached Qz1e.entry_call start body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,(neutral_stack_call f=true \/f=strlit "charge_gas") ->calls_here site f args ->preserves_invocation body e P site f args) ->
(forall u z amount rv,reached Qz1e.entry_call start expand_body u ->mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->store_banks e x ev rec ->evaluate(q,x)=(r,z) ->launch_flow r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall x z,globals z=globals x ->unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(body,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
refine(proj1(checked_extra_effects_sound body e Q T _(checked_function_invocation _ _ Q T copy_bnd _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args (or_intror eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Lemma metered_mcopy_rule {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached Qz1e.entry_call start mcopy_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,(neutral_stack_call f=true \/f=strlit "charge_gas") ->calls_here site f args ->preserves_invocation mcopy_body e P site f args) ->
(forall u z amount rv,reached Qz1e.entry_call start expand_body u ->mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->
executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
heap_ptr_at e hp0 ->w2n hp0<=scratchStart ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(mcopy_body,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec /\heap_ptr_at x hp0).
assert(T2:forall x z,memory_globals z=memory_globals x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx);split;[exact(Same x z D Px)|split;[exact(store_banks_data e x z ev rec D Bx)|unfold heap_ptr_at in *;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(checked_extra_effects_sound mcopy_body e Q T _(checked_function_invocation _ _ Q T mcp_bnd _ M 5)M mcopy_temporary_site _ mcopy_body mcopy_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold mcp_bnd,copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r (or_introl eq_refl) Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation mcopy_body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
* unfold heap_ptr_at in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r (or_intror(or_introl eq_refl)) Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args (or_intror eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation mcopy_body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
* unfold heap_ptr_at in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r (or_intror(or_intror eq_refl)) Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation mcopy_body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
* unfold heap_ptr_at in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold heap_ptr_at in *;rewrite Kz by(vm_compute;tauto);exact Hx.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Vx(load_cell_word _ _ _)Body)as(Mf & Gf).
apply(T2 x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px & Bx & Hx)Body Fl;apply mcopy_temporary_site_exact in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(temporary_scope_flow x z r Cx Body Fl)as ->.
destruct(temporary_scope_restores_heap x z hp0 Cx Hx Body)as(Hz & Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold heap_ptr_at in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk & Bf & Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb & cc & tp & _ & _ & Tp & Tr & _).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside & Closed & RootS).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(load_cell_word _ _ _)(load_cell_word _ _ _)L(load_cell_word _ _ _)
G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
End Qz2094.

Module Qz2095.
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
Import Qz1bf4 Qz1bf6 Qz1bf5 Qzd4 Qz3 Qz1 Qzed Qz2ee Qz3c4 Qz188a Qz1a9 Qzde Qz127b Qz473 Qz1582 Qz477 Qz18 Qz2c Qz1b1e Qz1ac2 Qz10 Qz3d2 Qz81 Qz54 Qz5 Qz1e Qzc Qz3b9 Qz3c3 Qz1595 Qz149 Qz63.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import ListNotations.

Lemma exception_credit {F}(x z:state 64 F) ev rec err rv:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
has_word x(strlit "err")err ->evaluate(function_body guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap ((Ev & Cur & (empty & Empty) & _) & _) Arg Body.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell x ev 64)as[reg]eqn:R;destruct(gas_cell x ev 192)as[spill]eqn:S;destruct(gas_cell x ev 184)as[spent]eqn:P.
pose proof(frame_slot_read x ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R)as Left.
pose proof(frame_slot_read x ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,cell_nat;rewrite R,S.
exact(handler_spendable_bound x z ev rec empty err reg spill spent rv (proj1 M) Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Theorem nullary_dispatch_credit {F}(s t:state 64 F)ev rec(op:word 64) f body:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->
executing_stack_state y ev rec /\spendable y ev<=spendable s ev) ->
eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros Route Fn Keep Fetch M Fr Gap Call.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\spendable z ev<=spendable s ev).
{ intros z r Run Good.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>executing_stack_state x ev rec /\spendable x ev<=spendable s ev)
r Route (nullary_lookup _ _ Fn) eq_refl M);[| |exact Run|exact Good].
- intros x y D (W & B);split;[exact(executing_stack_data x y ev rec D W)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst D:memory y=memory x);exact B.
- intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & B);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
change(spendable(state_frame t)ev<=spendable s ev);rewrite End.
exact(N.le_trans _ _ _ (exception_credit entry u ev rec err v Mz Fr Gap Lz Arg Body) B).
Qed.

Theorem output_dispatch_credit {F}(start s t:state 64 F)(rev:bool) ev rec:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
aligned_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->evaluate(frame_dispatch_call,s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(nullary_body_reached start s t _ _ _ (output_nullary rev) (output_code rev) Root Fetch M Call)as Hit.
refine(nullary_dispatch_credit s t ev rec _ _ _ (output_nullary rev)(output_code rev)_ Fetch M Fr Gap Call).
intros o y Body Flow;split.
- exact(proj1(reached_output_alignment start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow)).
- exact(output_body_credit start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena (proj1 Live) Body Flow).
Qed.
End Qz2095.

Module Qz2096.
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
Import Qze6b Qz165e Qz1b1d Qz1af7 Qz4c4 Qz1ac0 Qz3 Qz2b5 Qz1b25 Qz1 Qz188a Qzf98 Qz44f Qz4a Qzde Qz127b Qz1abc Qz1b26 Qz477 Qz18 Qz1aee Qz2c Qze6a Qz1b1e Qz2ac Qz31e Qz81 Qz479 Qz55 Qze3 Qz5 Qz1e Qz12c1 Qz4b5 Qz1b16 Qz159 Qz173 Qz49 Qz63 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

(* Strengthen the KECCAK rule with the reached expansion site and the
   distinction between gas charges and gas-neutral stack operations. *)
Lemma metered_keccak_rule {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached Qz1e.entry_call start keccak_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,(neutral_stack_call f=true \/f=strlit "charge_gas") ->calls_here site f args ->preserves_invocation keccak_body e P site f args) ->
(forall u z amount rv,reached Qz1e.entry_call start expand_body u ->mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n heap_limit ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
heap_ptr_at e hp0 ->w2n sponge_frontier<=w2n hp0 ->w2n hp0<=w2n heap_limit ->
FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n sponge_frontier ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(keccak_body,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0 & Roof & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec /\heap_ptr_at x hp0 /\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,memory_globals z=memory_globals x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx & Sx & Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(store_banks_data e x z ev rec D Bx)|]].
unfold heap_ptr_at in *;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(checked_extra_effects_sound keccak_body e Q T _(checked_function_invocation _ _ Q T out_bnd _ M 5)M keccak_tail_site _ keccak_body keccak_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx & Sx & Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold out_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(kkeys_kept x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation keccak_body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Chg;subst f.
pose proof(kkeys_kept x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args (or_intror eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation keccak_body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(expand_sponge_kept x z args expand_body ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold heap_ptr_at in *;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px & Bx & Hx & Sx & Dx)Body Fl;apply keccak_tail_site_exact in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n heap_limit=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:store_banks e y' ev rec)by(apply(hi_kept_banks e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold heap_ptr_at in *;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:kt_call_ok keccak_body e Q(strlit "stack_push")).
{ unfold kt_call_ok;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:calls_here(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args (or_introl eq_refl) Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(banked_stack_invocation keccak_body e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(push_keys_kept y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs & _ & L & _);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(preserves_key_sound(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(stack_push_entry_width y0 args b ls sh(proj1 My)Enter)as(-> & Width).
pose proof(proj1(proj1 Bk))as(Vy & _ & _ & Sty).
pose proof(push_buffer(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(push_arenas(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold heap_ptr_at in *;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base & sp & cap & fp & top & B8 & S16 & C232 & Le & (Pos & Le1024) & _).
destruct(caught_stack_push(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_ & _ & Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:kt_call_ok keccak_body e Q(strlit "pc_add")).
{ unfold kt_call_ok;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:calls_here(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(kkeys_kept y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args (or_introl eq_refl) Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(banked_stack_invocation keccak_body e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(buffer_fields_transfer y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(slot_buffer_word y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(keccak_tail_rule x z r Q keccak_body e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End Qz2096.

Module Qz2097.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ab1 Qz1c5f Qz1c5e Qz1b6f Qz1af5 Qz1af8 Qz1aa2 Qz1b10 Qz1afc Qz1b08 Qzd4 Qz3c9 Qz189e Qz188a Qz1a9 Qz4a Qzde Qz152b Qz1ae9 Qz1582 Qz1aff Qz18 Qz2c Qz2ac Qz81 Qz1be6 Qz5 Qz1e Qz1895 Qz1b70 Qz1b71.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Import SourceSemantics.
Import ListNotations.
Definition local_bytes:list N:=[86;87;92;53;64;4;5;6;7;9;8;74].
Definition local_block {F}(s:state 64 F):=exists bs,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.

Lemma local_dispatch_length input ctxt s0 k s t ev rec b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->List.In b local_bytes ->local_block s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros D start M0 At Fetch Byte (bs & Bs & Fit) Fr Gap Live Call.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:kept_class ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:bank_apart s ev(ev+n2w 32)%w).
{ intros bank c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base & h & cap & fp & top & B' & _ & C' & _ & _ & _ & L & _).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;right;lia. }

set(addr:=(ev+n2w 32)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;pose proof(proj1 Fr);lia).
assert(Hand:handler_outside ev rec addr).
{ unfold addr;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
- cbn in I;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cell:cellP s ev rec addr(memory s addr))by(exact(conj Live(conj Apart eq_refl))).
assert(Jump:forall c,b=jump_byte c ->bank_words s t ev rec /\gas_cell t ev 32=gas_cell s ev 32).
{ intros c ->;split;[exact(jump_frame_banks c s t ev rec Fetch M Fr Gap Live Call)|].
exact(jump_frame_cell c s t ev rec addr Fetch M Fr Gap Class (proj2 Class 0 (or_introl eq_refl)) Hand Cell Call). }
destruct Byte as[<-|[<-|[<-|[<-|[<-|Ar]]]]].
- exact(Jump false eq_refl).
- exact(Jump true eq_refl).
- split;[exact(tload_frame_bank input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
exact(tload_dispatch_cell input ctxt s0 k s t ev rec addr D At Fetch M Fr Gap Class Hand High Cell Call).
- split;[exact(calldata_frame_bank input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
destruct calldata_nullary_route as(R & Fn).
exact(nullary_cell input ctxt s0 k s t ev rec _ _ _ addr D R Fn
(calldata_cell_body input ctxt s0 k ev rec addr(memory s addr)D Fr Gap Class High) At Fetch M Fr Gap Hand Cell Call).
- split.
+ exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D At ltac:(vm_compute;reflexivity) Fetch M Fr Gap Live Call).
+ exact(anc_dispatch_cell start s t ev rec addr bs _ M0 At ancestor_byte_checked Fetch Fr Gap Class Hand Bs Fit ltac:(right;lia) Cell Call).
- destruct(initialized_dispatch_after_digits input ctxt s0 k s D At)as(q & ws & B & W & Digits).
rewrite Bs in B;injection B as <-.
change(List.In b (arith_bytes++arith2_bytes))in Ar.
apply in_app_iff in Ar as[A|A].
+ assert(C:division_dispatch_check(n2w b)=true /\priced_arithmetic_byte(n2w b)=true).
{ destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D At (proj2 C) Fetch M Fr Gap Live Call)|].
exact(arith_dispatch_cell input ctxt s0 k s t ev rec addr ws _ D At (proj1 C) Fetch Fr Gap Class Hand W ltac:(lia) Cell Call).
+ destruct(arith2_byte_checks b A)as(C & Pr).
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D At Pr Fetch M Fr Gap Live Call)|].
exact(arith_dispatch_cell2 input ctxt s0 k s t ev rec addr ws _ D At C Fetch Fr Gap Class Hand W ltac:(lia) Cell Call).
Qed.
End Qz2097.

Module Qz2098.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz2093 Qz2092 Qzfb0 Qz8b1 Qzde Qze77 Qze83 Qz704 Qz188b Qz188f Qz1893 Qzd4 Qz4a.
Open Scope N_scope.

(* The status word at rec+32 may change. The link, saved parent length
   and root kind are all within the observed cells. *)
Lemma alignment_base_band {F}(s:state 64 F) base rec ev:
chain_aligned s base rec ev ->record_band ev rec base.
Proof.
intro Ch;induction Ch as[ev|rec ev parent prev Gap Fr High Room Fp P V Al Ch IH].
- now left.
- right;destruct IH as[->|[H R]];pose proof(w2n_lt parent);lia.
Qed.

Lemma observed_marked ev rec a:
w2n rec+104<=w2n ev ->marked_cells rec ev a ->observed_link ev rec a.
Proof.
intros Gap [[Small|High]|Large].
- replace a with (rec+n2w(w2n a-w2n rec))%w.
+ apply band_observes_link;[exact Gap|now left|lia|lia].
+ apply w2n_11;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- split;[now right|];intro E;subst a;rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
- replace a with (rec+n2w(w2n a-w2n rec))%w.
+ apply band_observes_link;[exact Gap|now left|lia|lia].
+ apply w2n_11;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma observed_alignment {F}(s t:state 64 F) base ev rec:
w2n rec+104<=w2n ev ->chain_aligned s base rec ev ->
gas_cell s base 16=panSem.Word(n2w 0) ->observed_equal s t ev rec ->
chain_aligned t base rec ev /\gas_cell t base 16=panSem.Word(n2w 0).
Proof.
intros Gap Ch Kind Keep;split.
- apply(chain_aligned_keep s t base rec ev Ch);intros a M;exact(Keep a(observed_marked ev rec a Gap M)).
- unfold gas_cell;rewrite Keep;[exact Kind|].
apply band_observes_link;[exact Gap|exact(alignment_base_band s base rec ev Ch)|lia|lia].
Qed.

Theorem stationary_alignment {F}(s t:state 64 F) base credit ev rec:
metered_frame s base credit ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->observed_equal s t ev rec ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
(gas_cell t ev 32=gas_cell s ev 32 \/len_aligned t ev) ->aligned_at t base.
Proof.
intros(_ & e & r & A & C & Al & Ch & Kind) E R Gap Keep At Rt Len.
unfold active_child in A,E;rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
exists ev,rec;split;[exact At|split;[exact Rt|split]].
- destruct Len as[Same|L];[exact(len_aligned_keep s t ev Al Same)|exact L].
- exact(observed_alignment s t base ev rec Gap Ch Kind Keep).
Qed.
End Qz2098.

Module Qz2099.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze6b Qz2098 Qz1ff8 Qzfb0 Qz2ac Qz3ce Qz1da Qz81 Qz54 Qz2093 Qz2092 Qz1f4d Qzd4 Qz2ee Qz1893 Qz188a Qz1889 Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz189a Qz473 Qz477 Qzf46 Qzf Qz18 Qz1374 Qz2c Qze6a Qz10 Qz55 Qze3 Qz5 Qz1e Qzc Qz1895 Qze63 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma aligned_stack_length {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=dispatch_entry s op).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:kept_class ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:bank_apart s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base & h & cap & fp & top & B' & _ & C' & _ & _ & _ & L & _).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;right;lia. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\gas_cell z ev 32=gas_cell s ev 32).
{ intros z r Run Good;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
assert(Flow:launch_flow r)by(destruct r;exact Good ||contradiction).
split;[exact(executing_stack_phrase leaf en z ev rec fuel r Check M Fr (proj1 Live) (proj1(proj2 Live)) (proj2(proj2 Live)) Run Flow)|].
exact(stack_phrase_kept leaf en z ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(proj1 Lz)as(E & C & Empty & _).
destruct(Qze63.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_ & Keep).
rewrite <-Before;unfold gas_cell;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+ cbn in I;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+ rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2099.

Module Qz209a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze6b Qz2099 Qz1bf3 Qze68 Qzd4 Qz3 Qz1 Qz189e Qz1899 Qz188a Qz1889 Qz189b Qz1594 Qz1591 Qz1a9 Qz4a Qzde Qz473 Qz1582 Qz477 Qz18 Qz2c Qze6a Qz55 Qz491 Qz5 Qz157e Qz157c Qz4f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import SourceSemantics.

Lemma position_length {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->executing_stack_state s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Gap I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Run.
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition length_state {F}(origin x:state 64 F) ev rec:=executing_stack_state x ev rec /\gas_cell x ev 32=gas_cell origin ev 32.
Lemma length_state_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->length_state origin x ev rec ->length_state origin y ev rec.
Proof.
intros D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
unfold gas_cell;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.

Lemma bank_phrase_length {F}(origin x y:state 64 F) ev rec stmt fuel rr:
w2n rec+104<=w2n ev ->checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->frame_record ev ->length_state origin x ev rec ->evaluate(stmt,x)=(rr,y) ->
launch_flow rr ->length_state origin y ev rec.
Proof.
intros Gap Check M Fr ((St & Bk & R) & W) E Flow;split.
- exact(executing_stack_phrase stmt x y ev rec fuel rr Check M Fr St Bk R E Flow).
- exact(eq_trans(phrase_length stmt x y ev rec fuel rr Check M Fr Gap (conj St(conj Bk R)) E Flow)W).
Qed.

Lemma swap_length {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
length_state s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
refine(swap_dispatch_invariant ev rec (fun x=>length_state s x ev rec) _ _ _ _ b s t r Range O M Fr _ Run Flow).
- exact(fun x y=>length_state_data s x y ev rec).
- intros x (S & _);exact(proj1 S).
- exact(fun stmt x y fuel rr=>bank_phrase_length s x y ev rec stmt fuel rr Gap).
- intros x y i j sp rv Mx Fx I J H Li Lj (S & W) E.
split;[exact(proj1(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E))|].
exact(eq_trans(position_length x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E) W).
- exact(conj Live eq_refl).
Qed.
Lemma positioned_length_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
length_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
length_state origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(length_state_data origin u (set_locals(locals s)u) ev rec eq_refl).
destruct Live as(L & W).
destruct(swap_positions_executing en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(eq_trans(position_length en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)W)).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.


Theorem extended_swap_length {F} exchange(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->length_state s z ev rec).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>length_state s x ev rec) r Route Look eq_refl M
(fun x y=>length_state_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:length_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>length_state s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>length_state s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)];
first [exact(fun x (w:length_state s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>length_state_data s x y ev rec)
|exact(fun x y a b i j sp r=>positioned_length_call s x y ev rec a b i j sp r Gap)|idtac].
all:exact(fun stmt x y fuel rr=>bank_phrase_length s x y ev rec stmt fuel rr Gap). }
exact(call_length s t ev rec _ Fetch M Fr Gap Action Call).
Qed.

Theorem extended_length {F}(s t:state 64 F) ev rec hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_length false s t ev rec Fetch M Fr Gap Live Run).
+ exact(extended_swap_length true s t ev rec Fetch M Fr Gap Live Run).
- apply orb_true_iff in Old as[Swap|Other].
+ apply andb_true_iff in Swap as(L & H);apply N.leb_le in L,H.
refine(call_length s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;exact(swap_length b (dispatch_entry s (n2w b)) z ev rec r (conj L H) eq_refl M Fr Gap Live E Flow).
+ apply orb_true_iff in Other as[Push|Static].
* apply andb_true_iff in Push as(L & H);apply N.leb_le in L,H.
refine(call_length s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;set(en:=dispatch_entry s (n2w b))in *.
split;[exact(proj1(executing_immediate_dispatch b en z ev rec hp r (conj L H) eq_refl M Fr Low Gap Hp Hi Live E Flow))|].
exact(push_dispatch_length b en z ev rec hp r (conj L H) eq_refl M Fr Low Gap Hp Hi Live E Flow).
* exact(aligned_stack_length s t ev rec _ 3 Static Fetch M Fr Gap Live Run).
Qed.
End Qz209a.

Module Qz209b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ff8 Qz2098 Qz2093 Qz2092 Qz2090 Qz209a Qz1f4d Qzd4 Qz189e Qz1899 Qz188a Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2c Qz2ac Qz10 Qz81 Qz54 Qz55 Qz3ce Qz1ba8 Qze3 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Lemma outside_bank (op:word 8):extended_bank_byte(w2n op)=false ->List.In(w2n op)remaining_bank_bytes.
Proof.
intros Bad;unfold remaining_bank_bytes;refine(mapped_member N.of_nat (w2n op) (List.filter(fun i=>negb(extended_bank_byte(N.of_nat i)))opcode_bytes)
(N.to_nat(w2n op)) (N2Nat.id _) _).
refine(filter_member (fun i=>negb(extended_bank_byte(N.of_nat i))) (N.to_nat(w2n op)) opcode_bytes _ _);[exact(byte_member op)|].
now rewrite N2Nat.id,Bad.
Qed.

Definition alignment_pending {F}(s t:state 64 F) j:Prop:=
cleanup_step s t j \/
exists pc (b:word 8) u,eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(frame_dispatch_call,frame_call_state(before_selection s)pc)=(None,u) /\
state_frame t=state_frame u /\List.In(w2n b)remaining_bank_bytes.

Theorem bank_alignment {F}(start s t:state 64 F) j base credit:
mapped s ->banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
(alignment_pending s t j ->aligned_at t base) ->aligned_at t base.
Proof.
intros M (ev & rec & tail & root & stack & Live & Nest & _) (hp & fp & sp & (Hp & _) & _ & Hi & _) Meter Run Work Rest.
destruct(frame_iteration_split s t j (proj1 M)Run Work)as[Finish|(pc & u & b & cost & Pc & Fetch & Call & Grade & End & Cost)].
- exact(Rest(or_introl Finish)).
- destruct(extended_bank_byte(w2n b))eqn:Check.
2:{ apply Rest;right;exists pc,b,u;exact(conj Pc(conj Fetch(conj Call(conj End(outside_bank b Check))))). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
set(en:=frame_call_state(before_selection s)pc) in *.
destruct(extended_bank_byte_frame en u ev rec hp (w2n b) Check Fetch M Fr Low Gap Hp Hi Live Call)as(Next & Keep).
destruct(proj1(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
destruct(proj1 Live)as(E & R & _).
refine(stationary_alignment s t base credit ev rec Meter E R Gap _ Et Rt _).
+ intros a W;rewrite(f_equal (@memory 64 F) End:memory t=memory u);exact(Keep a W).
+ left;unfold gas_cell;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(extended_length en u ev rec hp (w2n b) Check Fetch M Fr Low Gap Hp Hi Live Call).
Qed.

Definition byte_meter_steps {F}(start head:state 64 F) cut:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
(forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->alignment_pending(dec_clock x)y j ->aligned_at y base) /\uncovered_debit x y credit.

Theorem byte_meter_sound {F}(start head:state 64 F) cut:
mapped start ->reached Qz1e.entry_call start driver head ->
byte_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros M Root Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Other & Gas).
split;[|exact Gas].
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix)))as Mx.
assert(Tick:metered_frame(dec_clock x)base credit).
{ destruct Meter as(G & ev & rec & E & C & Al & Ch & Kind).
split;[exact(potential_memory x (dec_clock x) credit eq_refl eq_refl G)|].
exists ev,rec;split;[exact E|split;[exact C|split;[exact Al|split;[|exact Kind]]]].
exact(chain_aligned_keep x (dec_clock x) base rec ev Ch (fun _ _=>eq_refl)). }
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
exact(bank_alignment start (dec_clock x)y j base credit Mx (bb_tick start x Bank) Arena Tick Run W (Other j W)).
Qed.
End Qz209b.

Module Qz209c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af9 Qz1957 Qz1afb Qz1b72 Qz1959 Qz1aea Qz1bb0 Qz2093 Qz1f4d Qz1afc Qz1bab Qz1af0 Qz89d Qz759 Qz189e Qz1ba5 Qz1bd Qz2e2 Qz1b9 Qz1b3 Qz1b4 Qz2c2 Qz1b0 Qz3de Qz741 Qz74a Qz1baf Qz1ba9 Qzf Qz18 Qz1374 Qz2e5 Qz2c Qz10 Qz81 Qz6f6 Qz1bae Qz1baa Qz1ba6 Qz3d0 Qz5 Qz1e Qzc Qz3b9 Qz1ba7 Qz1b70 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import SourceSemantics.


(* Local form of local_arithmetic_event_drop. The strict prefix supplies
   this head and its arena, without a global banked_prefixes assumption. *)
Theorem beacon_event_drop input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_buffer_head start s ->guest_arenas s ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->event_step(dec_clock s)t e ->
needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
reflected_potential d s=Some n ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~after_arithmetic_cases(dec_clock s)t j ->exists depth,gas_drop_check depth t n=true.
Proof.
intros D start Bank Arena At M On Tick Run Event Need Push Immediate Input Work Outside.
assert(NC:~cleanup_step(dec_clock s)t j)by(intro C;apply Outside;now left).
destruct(banked_tick _ _ (banked_buffer_launch start s Bank))
as(ev & rec & tail & origin & stack & Live & Nest & Spill & _).
pose proof Live as((Es & Rs & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ destruct On as(w & Guard & Pos);exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard Pos Tick)). }
assert(Obs:bank_words(dec_clock s)t ev rec).
{ destruct(classic(arithmetic_fetch(dec_clock s)))as[Fetch|Off].
{ destruct(arithmetic_step_observations input ctxt s0 k _ t ev rec j D Iter M Fr Gap Live Run Work Fetch)as[C|B];[contradiction|exact B]. }
assert(NoJumpRest:~after_jump_bank_cases(dec_clock s)t j)by(intro J;apply Outside;right;auto).
destruct(classic(unplaced_iteration(dec_clock s)t j))as[U0|U0].
- destruct(jump_step_observations (dec_clock s)t ev rec j M Fr Gap Live Run Work U0);congruence.
- destruct(placed_step_observations (dec_clock s)t ev rec j M Fr Gap Live Arena Run Work)as[Bad|Placed];[contradiction|exact Placed]. }
destruct Obs as(Next & Watch).
destruct Next as((Et & Rt & _) & _).
destruct(runnable_or_cleanup (dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
assert(Em:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D At ltac:(cbn;auto)).
assert(Pay:frame_gas_debit (dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(cleanup_actual_cost (dec_clock s)t j q (proj1 M) Run Work Event).
- destruct(classic(In(w2n b)buffer_or_arithmetic_bytes))as[Member|No].
{ unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;destruct Member as[Byte|[Byte|Member]].
- pose proof(reached_tload_gas input ctxt s0 k b q _ t j ev rec D Iter Run Work NC (eq_sym Byte) Fr (proj1 Live) Event);lia.
- pose proof(reached_calldata_gas input ctxt s0 k b q _ t j ev rec D Iter Run Work NC (eq_sym Byte) Fr (proj1 Live) Event);lia.
- pose proof(reached_arithmetic_gas input ctxt s0 k b q _ t j ev rec D Iter Run Work NC Member Fr (proj1 Live) Event);lia. }
assert(NoJumpRest:~after_jump_bank_cases(dec_clock s)t j).
{ intro J;apply Outside;right;split;[exact J|];intros(p & byte & P0 & B0 & Yes);apply No.
destruct Event as(pc & z & rv & Pc & B & _);rewrite(fetched_byte_agrees (dec_clock s)pc p b byte Pc P0 B B0);exact Yes. }
destruct(classic(unplaced_iteration(dec_clock s)t j))as[Unplaced|H].
{ destruct(unplaced_return_is_jump _ _ _ _ _ Event Unplaced NoJumpRest)as[B|B];
unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;
first[pose proof(jump_event_debit false (dec_clock s)t b q ev rec B M Fr (proj1 Live) Event)as PayJump;lia|
pose proof(jump_event_debit true (dec_clock s)t b q ev rec B M Fr (proj1 Live) Event)as PayJump;lia]. }
destruct(classic(144<=w2n b<=159))as[Range|OtherByte].
+ pose proof(swap_event_debit (dec_clock s)t b q ev Range M Fr Es (proj2(proj2(proj2(proj1 Live)))) Event)as Debit.
unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;lia.
+ pose proof(residual_local_member (dec_clock s)t b q j Event Need Push Immediate H)as Member.
pose proof(unpaid_local_after_swap _ Member OtherByte)as Unpaid.
destruct(neutral_unpriced(w2n b))eqn:Test.
* assert(InList:In(w2n b)remaining_local_debits)by(apply filter_In;split;[exact Unpaid|exact Test]).
unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;exact(remaining_return_debit (dec_clock s)t b q ev rec InList M Fr (proj1 Live) Event).
* unfold neutral_unpriced in Test;rewrite n2w_w2n in Test;destruct(charged_route_price 2 b)as[fee|]eqn:Q;[|discriminate Test].
apply N.eqb_neq in Test;pose proof(charged_route_return 2 b q fee (dec_clock s)t ev rec Q M Fr (proj1 Live) Event)as Debit.
unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(dispatch_burn_or_keep (dec_clock s)t (opcode_failed b q h) j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+ exfalso;destruct Event as(pc & z & ex & Pc & Fetch & _);destruct Keep as(p & u & P0 & Raise).
rewrite Pc in P0;injection P0 as <-;pose proof(dispatch_revert_byte (frame_call_state(before_selection(dec_clock s))pc) _ b (proj1 M) Raise)as Revert.
apply Outside;right;split.
* right;exists pc,b;split;[exact Pc|split;[exact Fetch|]];rewrite Revert;repeat split;discriminate || reflexivity.
* intros(p & byte & Pc0 & B0 & Yes);rewrite <-(fetched_byte_agrees (dec_clock s)pc p b byte Pc Pc0 Fetch B0),Revert in Yes;cbn in Yes;intuition discriminate.
+ unfold frame_gas_debit;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(frame_gas_debit_sound (dec_clock s)t ev rec e (Ready ev rec Es Rs) Rt Event Pay)as Drop.
exact(nested_local_drop (dec_clock s)t ev rec tail origin stack d n Nest (conj Es(conj Rs Spill)) Et Rt Watch Drop Input).
Qed.


Theorem beacon_event_credit input ctxt s0 k s t n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_buffer_head start s ->guest_arenas s ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->gas_potential s n ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~after_arithmetic_cases(dec_clock s)t j ->uncovered_debit s t n.
Proof.
intros D start Bank Arena At M On Run Pot Work Outside e Event Need Push Imm.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
destruct(proj1(reflected_potential_exact _ _) Pot)as(d & Read).
destruct(beacon_event_drop input ctxt s0 k s t e d n j D Bank Arena At M
(ex_intro _ w (conj G Pos)) Tick Run Event Need Push Imm Read Work Outside)as(depth & Check).
unfold gas_drop_check in Check;destruct(reflected_potential depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply reflected_potential_exact;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.
End Qz209c.

Module Qz209d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af9 Qz1959 Qz1aea Qz1bb0 Qz2093 Qz1f4d Qz1fc9 Qz89d Qz189e Qz188a Qz1ba5 Qz1a9 Qz1bd Qz1b9 Qz1b3 Qz1b4 Qz2c2 Qzde Qz1b0 Qz8c Qz3de Qzf Qz18 Qz1b07 Qz1b1b Qz1374 Qz2c Qz10 Qz1b73 Qz1bb7 Qz81 Qz6f6 Qz1ba6 Qz3d0 Qz5 Qz1e Qzc Qz3b9 Qz3c3 Qz1bb6 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import SourceSemantics.

Theorem prepared_event_credit input ctxt s0 k (byte:word 8)
(ready:state 64 HostMemory.HostMemory->Prop)s t n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
(forall s,ready s ->exists pc,eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w byte))) ->
(forall s t ev rec j,mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
~cleanup_step s t j ->guest_arenas s ->ready s ->bank_words s t ev rec) ->
(forall s t (b:word 8) price ev rec,w2n b=w2n byte ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->guest_arenas s ->ready s ->event_step s t(opcode_returned b price) ->
spendable t ev<spendable s ev) ->
banked_buffer_head start s ->guest_arenas s ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->gas_potential s n ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->ready(dec_clock s) ->uncovered_debit s t n.
Proof.
intros D start NotRevert FetchHead Observe Charge Bank Arena At M On Run Pot Work NC Mem e Event Need Push Imm.
destruct(proj1(reflected_potential_exact _ _) Pot)as(d & Input).
destruct(banked_tick _ _ (banked_buffer_launch start s Bank))
as(ev & rec & tail & origin & stack & Live & Nest & Spill & _).
pose proof Live as((Es & Rs & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Observe (dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next & Watch).
destruct Next as((Et & Rt & _) & _).
destruct(runnable_or_cleanup (dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct(FetchHead _ Mem)as(addr & Pc0 & B0).
assert(Em:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D At ltac:(cbn;auto)).
assert(Pay:frame_gas_debit (dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(cleanup_actual_cost (dec_clock s)t j q (proj1 M) Run Work Event).
- pose proof Event as(pc & z & rv & Pc & Fetch & _).
assert(Byte:w2n b=w2n byte)by exact(fetched_byte_agrees (dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
pose proof(Charge (dec_clock s)t b q ev rec Byte M Fr Gap Live Arena Mem Event)as Debit.
unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(dispatch_burn_or_keep (dec_clock s)t (opcode_failed b q h) j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+ exfalso;destruct Event as(pc & z & ex & Pc & Fetch & _);destruct Keep as(p & u & P0 & Raise).
rewrite Pc in P0;injection P0 as <-;pose proof(dispatch_revert_byte (frame_call_state(before_selection(dec_clock s))pc) _ b (proj1 M) Raise)as Revert.
pose proof(fetched_byte_agrees (dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;lia.
+ unfold frame_gas_debit;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(frame_gas_debit_sound (dec_clock s)t ev rec e (Ready ev rec Es Rs) Rt Event Pay)as Drop.
destruct(nested_local_drop (dec_clock s)t ev rec tail origin stack d n Nest (conj Es(conj Rs Spill)) Et Rt Watch Drop Input)as(depth & Check).
unfold gas_drop_check in Check;destruct(reflected_potential depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply reflected_potential_exact;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.

Lemma load_event_credit input ctxt s0 k s t n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_buffer_head start s ->guest_arenas s ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->gas_potential s n ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->prepared_mload(dec_clock s) ->uncovered_debit s t n.
Proof.
intros D start;apply(prepared_event_credit input ctxt s0 k (n2w 81) prepared_mload s t n j D ltac:(discriminate)
(fun s Ready=>proj1 Ready) (@mload_step_observations HostMemory.HostMemory)).
intros a z b price ev rec Byte M Fr Gap Live Arena Ready Event.
destruct Ready as(_ & Buf);pose proof(mload_event_debit a z b price ev rec Byte M Fr (proj1 Live)(Buf ev (proj1(proj1 Live))) Arena Event);lia.
Qed.

Lemma store_event_credit wide input ctxt s0 k s t n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_buffer_head start s ->guest_arenas s ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->gas_potential s n ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->prepared_store_for wide(dec_clock s) ->uncovered_debit s t n.
Proof.
intros D start;apply(prepared_event_credit input ctxt s0 k (n2w(memory_store_byte wide)) (prepared_store_for wide) s t n j D ltac:(destruct wide;discriminate)
(fun s Ready=>ltac:(destruct wide;exact(proj1 Ready))) (@store_step_observations HostMemory.HostMemory wide)).
intros a z b price ev rec Byte M Fr Gap Live Arena (_ & Ready) Event.
destruct(Ready ev (proj1(proj1 Live)))as(Buf & Check).
destruct(checked_store_fields a ev rec Fr (proj1 Live) Buf Check)as(cur & gas & Len & Gas & Cap & Align & Roof).
assert(ByteEq:w2n b=memory_store_byte wide)by(destruct wide;exact Byte).
pose proof(store_op_event_debit wide a z b price ev rec cur gas ByteEq M Fr Gap
(conj(conj Live(fun _ _=>eq_refl))(conj Buf Arena)) Len Gas Cap Align Roof Event);lia.
Qed.
End Qz209d.

Module Qz209e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b72 Qz209b Qz2093 Qz209c Qz209d Qz2092 Qz1f4d Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz1ff1 Qz8c Qz8b1 Qz127b Qz189a Qzf46 Qzf Qz18 Qz1da Qz1b1b Qz2c Qz2ac Qz10 Qz1b73 Qz81 Qze3 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Definition pending_gas_bytes:=List.filter (fun v=>negb ((v=?82)||(v=?83))) funded_residual_bytes.
Lemma pending_gas_exact:pending_gas_bytes=
[32;49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold pending_gas_bytes;rewrite funded_residual_bytes_checked;reflexivity. Qed.

Definition debit_pending {F}(s t:state 64 F) j:Prop:=
cleanup_step s t j \/
exists pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
List.In(w2n b)pending_gas_bytes.

Lemma debit_cases input ctxt s0 k s t base n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_buffer_head start s ->guest_arenas s ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->metered_frame s base n ->n<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->
(debit_pending(dec_clock s)t j ->uncovered_debit s t n) ->uncovered_debit s t n.
Proof.
intros D start Bank Arena At M On Run Live Limit Work Rest.
destruct(classical_dec(cleanup_step(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct(classical_dec(after_arithmetic_cases(dec_clock s)t j))as[Other|Known].
2:{ exact(beacon_event_credit input ctxt s0 k s t n j D Bank Arena At M On Run (proj1 Live) Work Known). }
assert(Buf:forall ev,active_child(dec_clock s)ev ->placed_frame_buffer(dec_clock s)ev).
{ intros ev E;destruct Bank as(e & rec & tail & root & stack & ((A & _) & _) & _ & _ & _ & _ & B & _).
change(active_child s ev)in E;unfold active_child in E,A;rewrite A in E;injection E as <-;exact B. }
destruct(classical_dec(mload_fetch(dec_clock s)))as[ReadyLoad|No].
{ exact(load_event_credit input ctxt s0 k s t n j D Bank Arena At M On Run (proj1 Live) Work NC (conj ReadyLoad Buf)). }
destruct(residual_fetched_byte (dec_clock s)t j (conj Other(or_intror No)))as[Done|(pc & b & Pc & Fetch & Member)];[contradiction|].
assert(Store:forall wide,w2n b=memory_store_byte wide ->uncovered_debit s t n).
{ intros wide Eq;refine(store_event_credit wide input ctxt s0 k s t n j D Bank Arena At M On Run (proj1 Live) Work NC _).
split;[exists pc;split;[exact Pc|rewrite <-Eq;exact Fetch]|].
intros ev E;split;[exact(Buf ev E)|].
exact(proj1(proj2(meter_ranges s (dec_clock s) (ex_intro _ base(ex_intro _ n(conj Live Limit))) eq_refl)) ev E). }
destruct(w2n b=?82)eqn:Wide;[apply N.eqb_eq in Wide;exact(Store true Wide)|].
destruct(w2n b=?83)eqn:Byte;[apply N.eqb_eq in Byte;exact(Store false Byte)|].
apply Rest;right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
apply List.filter_In;split;[exact Member|now rewrite Wide,Byte].
Qed.

Definition priced_meter_steps {F}(start head:state 64 F) cut:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
(forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->alignment_pending(dec_clock x)y j ->aligned_at y base) /\
(forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->debit_pending(dec_clock x)y j ->uncovered_debit x y credit).


Theorem priced_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
priced_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Steps;apply(byte_meter_sound start head cut M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al & Gas).
split;[exact Al|].
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
exact(debit_cases input ctxt s0 k x y base credit j D Bank Arena At (path_mapped _ _ _ _ M At)
On Run Meter Cap W (Gas j W)).
Qed.
End Qz209e.

Module Qz209f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz54 Qz55 Qz209b Qz2093 Qz209c Qz209d Qz2092 Qz1f4d Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz1ff1 Qz8c Qz8b1 Qz127b Qz189a Qzf46 Qzf Qz18 Qz1da Qz1b1b Qz2c Qz2ac Qz10 Qz1b73 Qz81 Qze3 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Import Qz2097 Qz209e Qz205b Qz188a Qz1afa Qz1b0 Qz2e5 Qz2098 Qz1374 Qz189e Qz1ba8 Qz8b1 Qzf0d Qz4f.
Definition pending_length_bytes:=List.filter (fun v=>negb(existsb (N.eqb v)local_bytes))remaining_bank_bytes.
Lemma pending_length_exact:pending_length_bytes=
[32;49;55;57;59;60;62;63;71;81;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold pending_length_bytes;rewrite remaining_bank_bytes_checked;reflexivity. Qed.

Definition length_pending {F}(s t:state 64 F) j:Prop:=
cleanup_step s t j \/
exists pc (b:word 8) u,eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(frame_dispatch_call,frame_call_state(before_selection s)pc)=(None,u) /\
state_frame t=state_frame u /\List.In(w2n b)pending_length_bytes.

Lemma block_at_packet {F}(s:state 64 F) bs tx msg fence first:
packet_prefix_owned s bs tx msg fence first ->local_block s.
Proof.
intros(P & (hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _) & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia].
Qed.

Lemma length_cases input ctxt s0 k s t base n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->banked_buffer_head start s ->local_block s ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->metered_frame s base n ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->
(length_pending(dec_clock s)t j ->aligned_at t base) ->
alignment_pending(dec_clock s)t j ->aligned_at t base.
Proof.
intros D start M Bank Block At On Run Meter Work Rest Pending.
destruct(classical_dec(cleanup_step(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct Pending as[Done|(pc & b & u & Pc & Fetch & Call & End & Byte)];[contradiction|].
destruct(existsb (N.eqb(w2n b))local_bytes)eqn:Test.
2:{ apply Rest;right;exists pc,b,u;split;[exact Pc|split;[exact Fetch|split;[exact Call|split;[exact End|]]]].
apply filter_In;split;[exact Byte|now rewrite Test]. }
apply existsb_exists in Test as(v & In & Eq);apply N.eqb_eq in Eq;subst v.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
destruct(local_dispatch_length input ctxt s0 k en u ev rec (w2n b) D M Caller Fetch In Block Fr Gap Live Call)
as((Next & Keep) & Len).
destruct(proj1(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
destruct(proj1 Live)as(E & R & _).
refine(stationary_alignment s t base n ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal (@memory 64 _) End:memory t=memory u);exact(Keep a W).
- left;unfold gas_cell;rewrite(f_equal (@memory 64 _) End:memory t=memory u);exact Len.
Qed.

Definition short_meter_steps {F}(start head:state 64 F) cut:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
(forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->length_pending(dec_clock x)y j ->aligned_at y base) /\
(forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->debit_pending(dec_clock x)y j ->uncovered_debit x y credit).



Theorem short_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
short_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Block Steps;apply(priced_meter_sound input ctxt s0 k head cut D M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al & Gas).
split;[|exact Gas].
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
intros j W;exact(length_cases input ctxt s0 k x y base credit j D M Bank (Block x Prefix On ltac:(lia))
At On Run Meter W (Al j W)).
Qed.
End Qz209f.

Module Qz20a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz54 Qz55 Qz209b Qz2093 Qz209c Qz209d Qz2092 Qz1f4d Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz1ff1 Qz8c Qz8b1 Qz127b Qz189a Qzf46 Qzf Qz18 Qz1da Qz1b1b Qz2c Qz2ac Qz10 Qz1b73 Qz81 Qze3 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Import Qz2097 Qz209e Qz205b Qz188a Qz1afa Qz1b0 Qz2e5 Qz2098 Qz1374 Qz189e Qz1ba8 Qz8b1 Qzf0d Qz4f.
Import Qz209f Qz1bf4 Qz1b0f Qz1b1b Qz1bb6 Qzfb0 Qz1893 Qzde.

Lemma memory_length_cases v:List.In v pending_length_bytes ->
v=81 \/v=82 \/v=83 \/List.In v pending_gas_bytes.
Proof.
rewrite pending_length_exact,pending_gas_exact.
intros I;repeat destruct I as[<-|I];try contradiction;cbn[List.In];repeat (first [left;reflexivity|right]).
Qed.

Lemma memory_alignment {F}(s t:state 64 F) ev rec b:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->store_range_check(memory s)ev=true ->
eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->(b=81 \/b=82 \/b=83) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\len_aligned t ev.
Proof.
intros M Fr Gap (Live & L) Buf Arena Check Fetch Byte Run.
destruct(checked_store_fields s ev rec Fr (proj1 Live) Buf Check)as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Byte as[->|[->| ->]].
- split;[exact(mload_dispatch_bank s t ev rec Fetch M Fr Gap Live Buf Arena Run)|].
exact(proj2(mload_dispatch_alignment s t ev rec Fetch M Fr Gap Buf Arena (conj Live L) Run)).
- split;[exact(proj1(store_op_dispatch_bank true s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(wide_store_dispatch_alignment s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof (conj Live L) Run)).
- split;[exact(proj1(store_op_dispatch_bank false s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(byte_store_dispatch_alignment s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof (conj Live L) Run)).
Qed.

Local Opaque pending_gas_bytes pending_length_bytes.
Lemma pending_alignment {F}(start s t:state 64 F) base credit j:
mapped s ->banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
(debit_pending(dec_clock s)t j ->aligned_at t base) ->
length_pending(dec_clock s)t j ->aligned_at t base.
Proof.
intros M (ev & rec & tail & root & stack & Live & Nest & _ & _ & _ & Buf & _) Arena Meter Limit Rest
[Done|(pc & b & u & Pc & Fetch & Call & End & Byte)];[exact(Rest(or_introl Done))|].
assert(Memory:w2n b=81 \/w2n b=82 \/w2n b=83 \/List.In(w2n b)pending_gas_bytes)by exact(memory_length_cases _ Byte).
destruct(classical_dec(List.In(w2n b)pending_gas_bytes))as[In|Off].
{ apply Rest;right;exists pc,b;exact(conj Pc(conj Fetch In)). }
assert(Three:w2n b=81 \/w2n b=82 \/w2n b=83)by(destruct Memory as[A|[A|[A|A]]];[left;exact A|right;left;exact A|right;right;exact A|exfalso;exact(Off A)]).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
pose proof(proj1(proj2(meter_ranges s s (ex_intro _ base(ex_intro _ credit(conj Meter Limit))) eq_refl)) ev E)as Check.
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
destruct(memory_alignment en u ev rec (w2n b) M Fr Gap (conj Live Aligned) Buf Arena Check Fetch Three Call)
as((Next & Keep) & Len).
destruct(proj1(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
refine(stationary_alignment s t base credit ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal (@memory 64 _) End:memory t=memory u);exact(Keep a W).
- right;exact(len_aligned_keep u t ev Len (f_equal (fun st:state 64 F=>memory st(ev+n2w 32)%w) End)).
Qed.

Definition joint_meter_steps {F}(start head:state 64 F) cut:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
debit_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Theorem joint_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
joint_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Block Steps;apply(short_meter_sound input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as Both.
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
split.
- intros j W;exact(pending_alignment start x y base credit j (path_mapped _ _ _ _ M At) Bank Arena Meter Cap
(fun P=>proj1(Both j W P))).
- intros j W P;exact(proj2(Both j W P)).
Qed.
End Qz20a0.

Module Qz20a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1893 Qz188f Qz4a Qz3d1 Qz8b1 Qz1374 Qz4b6 Qz5 Qz3be Qz3b9 Qz3c3 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

(* For range checks we only need an upper bound. The current frame can stop
   without paying for another instruction. Its ancestors keep their weights. *)
Theorem nested_credit {F}(s t:state 64 F) ev rec tail origin stack n:
nested_frames origin stack ((ev,rec)::tail) ->current_chain s ev rec tail ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->runnable_bit s ev rec=1 ->spendable t ev<=spendable s ev ->
gas_potential s n ->exists next,gas_potential t next /\next<=n.
Proof.
intros Nest (Es & Rs & Spill) Et Rt Obs On Drop Input.
destruct(nested_frame_geometry _ _ _ Nest)as((_ & Gap & _) & _).
assert(High:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(Same:chain_weight t tail=chain_weight s tail).
{ apply(total_footprint s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ Nest)) Obs)as End.
assert(N:n=chain_weight s ((ev,rec)::tail)).
{ apply(potential_determined s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(P:gas_potential t(chain_weight t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(chain_weight t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+runnable_bit t ev rec+chain_weight t tail<=
spendable s ev+1+runnable_bit s ev rec+chain_weight s tail).
assert(Bit:runnable_bit t ev rec<=1)by(unfold runnable_bit;destruct(_ && _)%bool;lia).
lia.
Qed.
End Qz20a1.

Module Qz20a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz20a0 Qz2093 Qz2095 Qz2097 Qz2092 Qz1bf4 Qz20a1 Qz1bf5 Qz209e Qz1f4d Qz1893 Qz189e Qz188a Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz127b Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz1b1e Qz1ac2 Qz2ac Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.



Definition stationary_meter {F}(start:state 64 F) byte:Prop:=
forall s t ev rec,reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w byte)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
aligned_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->forall origin,metered_head origin ->state_frame s=state_frame origin ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.

Lemma output_meter input ctxt s0 k rev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->stationary_meter start (output_byte rev).
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin _ _ Run.
split;[exact(output_dispatch_bank input ctxt s0 k s t rev ev rec D At Fetch Ms Fr Gap (proj1 Live) Buf Arena Run)|].
split;[exact(output_dispatch_alignment start s t rev ev rec M At Fetch Ms Fr Gap Live Buf Arena Run)|].
exact(output_dispatch_credit start s t rev ev rec M At Fetch Ms Fr Gap Live Buf Arena Run).
Qed.

Lemma stationary_meter_sound {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
stationary_meter start(w2n b) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
destruct(Rule en u ev rec Caller Fetch Ms Fr Gap (conj Live Aligned) Buf Arena s
(ex_intro _ base(ex_intro _ credit(conj Meter Limit))) eq_refl Call)as((Next & Keep) & Len & Pay).
destruct(proj1(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
assert(Obs:observed_equal s t ev rec).
{ intros a A;rewrite(f_equal (@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(len_aligned_keep u t ev Len);now rewrite(f_equal (@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) _ (proj1 Meter)).
change(spendable(state_frame t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.

Definition pending_after_output:=filter(fun v=>negb ((v=?243)||(v=?253)))pending_gas_bytes.
Lemma pending_after_output_exact:pending_after_output=
[32;49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold pending_after_output;rewrite pending_gas_exact;reflexivity. Qed.

Definition meter_pending {F}(bytes:list N)(s t:state 64 F) j:Prop:=
cleanup_step s t j \/
exists pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
List.In(w2n b)bytes.

Definition residual_meter_steps {F} (bytes:list N)(start head:state 64 F) cut:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
meter_pending bytes(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.


Theorem filter_meter_steps {F}(start head:state 64 F) cut bytes (test:N->bool):
mapped start ->reached Qz1e.entry_call start driver head ->
(forall v,List.In v bytes ->test v=true ->stationary_meter start v) ->
residual_meter_steps (filter(fun v=>negb(test v))bytes) start head cut ->
residual_meter_steps bytes start head cut.
Proof.
intros M Root Rule Rest x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Rest x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as H.
destruct(classical_dec(cleanup_step(dec_clock x)y j))as[Done|NC];[exact(H(or_introl Done))|].
destruct Pending as[Done|(pc & b & Pc & Fetch & Byte)];[contradiction|].
destruct(test(w2n b))eqn:C.
- pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
exact(stationary_meter_sound start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch (Rule _ Byte C)).
- apply H;right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
apply filter_In;split;[exact Byte|now rewrite C].
Qed.

Definition output_meter_steps {F}:=@residual_meter_steps F pending_after_output.

Theorem output_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
output_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Block Steps.
apply(joint_meter_sound input ctxt s0 k head cut D M Root Block).
change(residual_meter_steps pending_gas_bytes start head cut).
refine(filter_meter_steps start head cut pending_gas_bytes (fun v=>(v=?243)||(v=?253)) M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(output_meter input ctxt s0 k false D M).
- exact(output_meter input ctxt s0 k true D M).
Qed.
End Qz20a2.

Module Qz20a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2093 Qz2095 Qz2096 Qz2097 Qz1bf7 Qz1bf4 Qz1bf6 Qz1bf5 Qz20a2 Qzd4 Qz450 Qz1899 Qz44f Qzfb0 Qz1a9 Qz4a Qz1b4 Qzde Qz127b Qz1be4 Qz2065 Qz1b26 Qz1be3 Qz477 Qzf46 Qzf Qz18 Qz1da Qz2c Qz81 Qz5 Qz1e Qz63 Qz4f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.




Lemma keccak_metered_body {F}(start e y:state 64 F) ev rec o:
mapped start ->reached Qz1e.entry_call start keccak_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->placed_frame_buffer e ev ->guest_arenas e ->keccak_ready e ->
aligned_stack e ev rec ->evaluate(keccak_body,e)=(o,y) ->launch_flow o ->metered_stack e y ev rec.
Proof.
intros M Root Me Fr Gap Rlo Buf Arena((Ste & Pde & As & Ap & Sp & Pf) & Fl) Live Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
assert(Hlim:w2n hp0<=w2n heap_limit)by(change(w2n heap_limit)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0 & Roof0 & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(metered_keccak_rule start e y ev rec hp0 sponge_state_address sponge_pad_address _ o (proj1 M) Root Me Fr Gap Rlo
(fun x z E=>metered_data e x z ev rec E) (metered_writer _ e ev rec Me Fr Gap) (metered_expansion start e ev rec M Fr Gap)
_ Ptr Hf Hlim Ste Pde As Ap Sp Pf (conj Live(N.le_refl _)) (proj1 Live) Buf Arena Run Flow).
intros x z Limit G Keep Sx Sz ((_ & L) & B).
change(w2n heap_limit)with scratchStart in Limit.
assert(Cells:forall i,i<=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Keep;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(len_aligned_keep x z ev L (Cells 32 ltac:(lia))))|].
rewrite(spendable_fields x z ev (Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.

Lemma keccak_meter input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->stationary_meter start 32.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin _ _ Run.
pose proof(executing_stack_floor s ev rec (proj1 Live))as Low.
pose proof(keccak_ready_at_dispatch start s M (Qz450.declaration_base guestAst _ s0 D) At)as Ready.
split;[exact(keccak_dispatch_bank input ctxt s0 k s t ev rec D At Fetch Ms Fr Gap Low (proj1 Live) Buf Arena Ready Run)|].
pose proof(nullary_body_reached start s t _ _ _ keccak_nullary keccak_lookup At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 32))))in *.
pose proof(keccak_metered_body start e)as K.
assert(Body:forall o y,evaluate(keccak_body,e)=(o,y) ->launch_flow o ->metered_stack e y ev rec)
by(intros o y;exact(K y ev rec o M Hit Ms Fr Gap Low Buf Arena Ready Live)).
split.
- refine(proj2(nullary_aligned_run s t ev rec _ _ _ keccak_nullary keccak_lookup _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(nullary_dispatch_credit s t ev rec _ _ _ keccak_nullary keccak_lookup _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L & _) & B);exact(conj L B).
Qed.

Definition pending_after_keccak:=filter(fun v=>negb(v=?32))pending_after_output.
Lemma pending_after_keccak_exact:pending_after_keccak=
[49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold pending_after_keccak;rewrite pending_after_output_exact;reflexivity. Qed.

Definition keccak_meter_steps {F}:=@residual_meter_steps F pending_after_keccak.

Theorem keccak_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
keccak_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Block Steps.
apply(output_meter_sound input ctxt s0 k head cut D M Root Block).
refine(filter_meter_steps start head cut pending_after_output (fun v=>v=?32) M Root _ Steps).
intros v _ Test;apply N.eqb_eq in Test;subst v;exact(keccak_meter input ctxt s0 k D M).
Qed.
End Qz20a3.

Module Qz20a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2093 Qz2094 Qz2095 Qz20a3 Qz2097 Qz2092 Qz1bf7 Qz1bf4 Qz1bf6 Qz1bf5 Qz20a2 Qz1b1f Qzd4 Qz1b25 Qz1899 Qzfb0 Qz1a9 Qz4a Qz1b4 Qzde Qz127b Qz477 Qzf46 Qzf Qz18 Qz1ae4 Qz1bbe Qz1da Qz2c Qz81 Qz5 Qz1e Qz1b1c Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Lemma rdc_metered_body {F}(start e y:state 64 F) ev rec cur gas o:
mapped start ->reached Qz1e.entry_call start rdc_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
aligned_stack e ev rec ->evaluate(rdc_body,e)=(o,y) ->launch_flow o ->metered_stack e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(metered_copy_rule start e y rdc_body rdc_mark ev rec _ o rdc_copy_checked (proj1 Cs) Root M Fr Gap(fun x z E=>metered_data e x z ev rec E)
(metered_writer _ e ev rec M Fr Gap) (metered_expansion start e ev rec Cs Fr Gap) _ _ (conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros q Mark x r z At Bx Body Fl;exact(rdc_writer e ev cur gas M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz ((_ & L) & B).
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo & Hi).
assert(Cells:forall i,i<=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply W;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(len_aligned_keep x z ev L (Cells 32 ltac:(lia))))|].
rewrite(spendable_fields x z ev (Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.

Lemma rdc_meter input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->stationary_meter start 62.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
pose proof(executing_stack_floor s ev rec (proj1 Live))as Low.
destruct(copy_cells s ev Buf Arena (proj1(meter_ranges origin s Meter Eq) ev(proj1(proj1(proj1 Live)))))as(Lc & Gc & Gc2 & Alc & Rfc).
split;[exact(rdc_dispatch_bank input ctxt s0 k s t ev rec _ _ D At Fetch Ms Fr Gap (proj1 Live) Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
pose proof(nullary_body_reached start s t _ _ _ rdc_nullary rdc_lookup At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 62))))in *.
pose proof(rdc_metered_body start e)as K.
assert(Body:forall o y,evaluate(rdc_body,e)=(o,y) ->launch_flow o ->metered_stack e y ev rec)
by(intros o y;exact(K y ev rec _ _ o M Hit Ms Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live)).
split.
- refine(proj2(nullary_aligned_run s t ev rec _ _ _ rdc_nullary rdc_lookup _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(nullary_dispatch_credit s t ev rec _ _ _ rdc_nullary rdc_lookup _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L & _) & B);exact(conj L B).
Qed.


Lemma mcopy_metered_body {F}(start e y:state 64 F) ev rec cur gas o:
mapped start ->reached Qz1e.entry_call start mcopy_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
aligned_stack e ev rec ->evaluate(mcopy_body,e)=(o,y) ->launch_flow o ->metered_stack e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
pose proof Fr as(Pf0 & Roof0 & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(metered_mcopy_rule start e y ev rec hp0 cur gas _ o (proj1 Cs) Root M Fr Gap Rlo(fun x z E=>metered_data e x z ev rec E)
(metered_writer _ e ev rec M Fr Gap) (metered_expansion start e ev rec Cs Fr Gap) _ Lc Gc Gc2 Alc Rfc Ptr High (conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros x z Gl W Sx Sz ((_ & L) & B).
assert(Cells:forall i,i<=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply W;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(len_aligned_keep x z ev L (Cells 32 ltac:(lia))))|].
rewrite(spendable_fields x z ev (Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.

Lemma mcopy_meter input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->stationary_meter start 94.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
pose proof(executing_stack_floor s ev rec (proj1 Live))as Low.
destruct(copy_cells s ev Buf Arena (proj1(meter_ranges origin s Meter Eq) ev(proj1(proj1(proj1 Live)))))as(Lc & Gc & Gc2 & Alc & Rfc).
split;[exact(mcopy_dispatch_bank input ctxt s0 k s t ev rec _ _ D At Fetch Ms Fr Gap Low (proj1 Live) Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
pose proof(nullary_body_reached start s t _ _ _ mcopy_nullary mcopy_lookup At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 94))))in *.
pose proof(mcopy_metered_body start e)as K.
assert(Body:forall o y,evaluate(mcopy_body,e)=(o,y) ->launch_flow o ->metered_stack e y ev rec)
by(intros o y;exact(K y ev rec _ _ o M Hit Ms Fr Gap Low Buf Arena Lc Gc Gc2 Alc Rfc Live)).
split.
- refine(proj2(nullary_aligned_run s t ev rec _ _ _ mcopy_nullary mcopy_lookup _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(nullary_dispatch_credit s t ev rec _ _ _ mcopy_nullary mcopy_lookup _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L & _) & B);exact(conj L B).
Qed.


Definition pending_after_moves:=filter(fun v=>negb((v=?62)||(v=?94)))pending_after_keccak.
Lemma pending_after_moves_exact:pending_after_moves=
[49;55;57;59;60;63;71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold pending_after_moves;rewrite pending_after_keccak_exact;reflexivity. Qed.

Definition move_meter_steps {F}:=@residual_meter_steps F pending_after_moves.

Theorem move_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
move_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Block Steps.
apply(keccak_meter_sound input ctxt s0 k head cut D M Root Block).
refine(filter_meter_steps start head cut pending_after_keccak (fun v=>(v=?62)||(v=?94)) M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(rdc_meter input ctxt s0 k D M).
- exact(mcopy_meter input ctxt s0 k D M).
Qed.
End Qz20a4.

Module Qz20a5.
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
Import Qz165e Qz1b1d Qz1af7 Qz1ac0 Qz3 Qz1b25 Qz1 Qz188a Qzf98 Qz4a Qzde Qz127b Qz1abc Qz473 Qz477 Qz18 Qz1aee Qz9d Qz2c Qze6a Qz1b1e Qz2ac Qz31e Qz81 Qz479 Qz55 Qz6f5 Qze3 Qz5 Qz1e Qz12c1 Qz4b5 Qz1b16 Qz1b1c Qz173 Qz49 Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

(* Strengthen the buffer reader rule with the reached expansion site and the
   distinction between gas charges and gas-neutral stack operations. *)
Lemma metered_reader_rule {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop) o:
checked_extra_effects mark(effect_function(copy_bnd_w w)5)body=true ->
panSem.code start=guest_table ->reached Qz1e.entry_call start body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,(neutral_stack_call f=true \/f=strlit "charge_gas") ->calls_here site f args ->preserves_invocation body e P site f args) ->
(forall u z amount rv,reached Qz1e.entry_call start expand_body u ->mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->store_banks e x ev rec ->evaluate(q,x)=(r,z) ->launch_flow r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->calls_here site w args ->store_banks e x ev rec ->
Qz81.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall x z,globals z=globals x ->unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(body,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
refine(proj1(checked_extra_effects_sound body e Q T _(checked_function_invocation _ _ Q T(copy_bnd_w w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold copy_bnd_w,copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args (or_intror eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G & W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
End Qz20a5.

Module Qz20a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2093 Qz20a4 Qz2095 Qz2097 Qz2092 Qz1bf7 Qz1bf4 Qz1bf6 Qz20a2 Qz208f Qz20a5 Qz1b24 Qzd4 Qz1b25 Qz2ee Qz188a Qzfb0 Qz1a9 Qz4a Qz1b4 Qzde Qz127b Qz473 Qz477 Qz1adc Qzf46 Qzf Qz18 Qz1da Qz2c Qz2ac Qz10 Qz81 Qz55 Qze3 Qz5 Qz1e Qzc Qz1b1c Qze63 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Lemma reader_metered_body {F}(start e y:state 64 F) ev rec cur gas bs o:
mapped start ->reached Qz1e.entry_call start reader_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
aligned_stack e ev rec ->evaluate(reader_body,e)=(o,y) ->launch_flow o ->metered_stack e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(metered_reader_rule start e y reader_body(fun _=>false)(strlit "buffer_read") ev rec _ o reader_checked (proj1 Cs) Root M Fr Gap(fun x z E=>metered_data e x z ev rec E)
(metered_writer _ e ev rec M Fr Gap) (metered_expansion start e ev rec Cs Fr Gap) _ _ _ (conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(reader_call_footprint e ev cur gas bs M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz ((_ & L) & B).
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo & Hi).
assert(Cells:forall i,i<=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply W;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(len_aligned_keep x z ev L (Cells 32 ltac:(lia))))|].
rewrite(spendable_fields x z ev (Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.


Lemma metered_dispatch {F}(s t:state 64 F) ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->metered_stack s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->metered_stack s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call.
set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as((Lz & Al) & Pay);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Qze63.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Kept).
apply(metered_data s u t ev rec(f_equal (@memory_globals _)End));split.
2:{ exact(N.le_trans _ _ _ (exception_credit entry u ev rec err v Mz Fr Gap Lz Arg Body)Pay). }
split.
+ exact(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body).
+ apply(len_aligned_keep z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
* cbn in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
* rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma reader_meter input ctxt s0 k (data:bool):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->stationary_meter start (if data then 55 else 57).
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
assert(Fetch':eval s frame_opcode_fetch=Some(ValWord(copy_code data)))by(destruct data;exact Fetch).
destruct(copy_cells s ev Buf Arena (proj1(meter_ranges origin s Meter Eq) ev(proj1(proj1(proj1 Live)))))as(Lc & Gc & Gc2 & Alc & Rfc).
split;[exact(copy_dispatch_bank input ctxt s0 k s t data ev rec _ _ D At Fetch' Ms Fr Gap (proj1 Live) Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(copy_code data))=(r,z) ->finish_or_error r ->metered_stack s z ev rec).
{ intros z r Step Flow.
apply(copy_dispatcher_action s t data _ z r Ms Fetch' Run(fun x y E=>metered_data s x y ev rec(f_equal(@memory_globals _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:launch_flow o)by(destruct o;exact Good ||contradiction).
destruct(reader_metered_body start e y ev rec _ _(n2w 3)o M(reached_trans _ _ _ _ _ _ At Hit)(path_mapped _ _ _ _ Ms Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(aligned_stack_data s e ev rec MG Live)Body Fl)as(L & Pay).
split;[exact L|].
rewrite(spendable_fields s e ev (Gs 64)(Gs 192))in Pay;exact Pay. }
destruct(metered_dispatch s t ev rec _ Fetch' Ms Fr Gap Action Run)as((_ & Al) & Pay);exact(conj Al Pay).
Qed.

Definition pending_after_readers:=filter(fun v=>negb((v=?55)||(v=?57)))pending_after_moves.
Lemma pending_after_readers_exact:pending_after_readers=
packet_writers.
Proof. unfold pending_after_readers;rewrite pending_after_moves_exact;reflexivity. Qed.

Definition reader_meter_steps {F}:=@residual_meter_steps F packet_writers.

Theorem reader_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
reader_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Block Steps.
apply(move_meter_sound input ctxt s0 k head cut D M Root Block).
unfold reader_meter_steps in Steps;rewrite <-pending_after_readers_exact in Steps.
refine(filter_meter_steps start head cut pending_after_moves (fun v=>(v=?55)||(v=?57)) M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(reader_meter input ctxt s0 k true D M).
- exact(reader_meter input ctxt s0 k false D M).
Qed.
End Qz20a6.

Module Qz20a7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzbcc Qzab2 Qz3 Qzc14 Qz1268 Qze1 Qz81 Qz3ab Qz1269 Qze3 Qz5 Qz1010.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).

Import Qz1b2a Qz18b4 Qz1ac0 Qz318 Qz2c8.

Import Qz1b2b Qz1b31 Qz1b32 Qz477 Qzfbb Qz8f Qz165e Qz12c4 Qz17b Qz100d Qz16a Qz1 Qz18 Qzde Qz8b1 Qzd4 Qz31e Qz173.
Import Parameters.

Import Qz1b33 Qz2ac Qz101e Qz8b1 Qz1 Qz54.
Import finite_map alist.
Import list.
Theorem reached_log_append {F}(en x t:state 64 F) args ev r:
mapped en ->active_child x ev ->lreach log_body en (panLang.Call(Some(None,None))(strlit "log_append")args)x ->
evaluate(panLang.Call(Some(None,None))(strlit "log_append")args,x)=(r,t) ->launch_flow r ->
exists u z log rv,has_word u(strlit "e")ev /\has_word u(strlit "log")log /\mapped u /\
state_frame u=state_frame x /\evaluate(function_body guestFn_log_append,u)=(Some(panSem.Return rv),z) /\state_frame t=state_frame z.
Proof.
intros M Ev At Run Flow.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(path_mapped _ _ _ _ M R)as X.
pose proof(allcalls_reach _ _ _ _ _ _ At(conj eq_refl eq_refl))as Sites.
change(List.In args [[Var Global(strlit "ev");Var Local(strlit "log")]])in Sites;destruct Sites as[<-|[]].
destruct(log_writing_call_returns x t _ _ r (proj1 X) (or_intror(or_intror(or_introl eq_refl))) Run Flow)
as(body & ls & rt & rv & z & (vs & Args & Look & Tick) & Exec & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold active_child in Ev;rewrite Ev in Args.
destruct(FLOOKUP(locals x)(strlit "log"))as[value|]eqn:Read;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 X:code x=guest_table),Fn in Look.
destruct(_ && _)%bool eqn:B in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as(_ & Sh);apply bool_decide_spec in Sh.
assert(Shv:One=shape_of value)by(inversion Sh as[|? ? ? ? ? Tail];subst;inversion Tail;subst;assumption).
destruct value as[[log]|fields|name fields];cbn[shape_of]in Shv;try discriminate Shv.
lazymatch type of Exec with evaluate(_,?u)=_=>exists u,z,log,rv end.
split;[|split;[|exact(conj X(conj eq_refl(conj Exec eq_refl)))]];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz20a7.

Module Qz20a8.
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

Import Qz1373 Qz134f Qzd4 Qz3 Qz1 Qz18c6 Qzde Qz18 Qz5 Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.


(* A vector keeps its allocation or moves into the heap allocated since
   entry. A two-slot result can only arise from a one-slot input. *)
Definition vector_origin {F}(en x:state 64 F) l (floor:N)(hp:word 64):Prop:=
forall data cap,gas_cell x l 0=panSem.Word data ->gas_cell x l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(gas_cell en l 0=panSem.Word data /\gas_cell en l 16=panSem.Word(n2w cap)) \/
(floor<=w2n data /\w2n data+8*cap<=w2n hp /\2<=cap /\(3<=cap \/gas_cell en l 16=panSem.Word(n2w 1))).

Lemma vector_origin_start {F}(s:state 64 F) l floor hp:vector_origin s s l floor hp.
Proof. intros d c D C _;now left. Qed.

Lemma vector_origin_frame {F}(en s t:state 64 F)l floor hp top:
vector_origin en s l floor hp ->w2n hp<=w2n top ->
(forall i,i=0 \/i=16 ->gas_cell t l i=gas_cell s l i) ->
vector_origin en t l floor top.
Proof.
intros O Grow Keep d c D C Small.
rewrite Keep in D,C by auto.
destruct(O d c D C Small)as[Old|(Low & Bound & Size)];[now left|right;split;[exact Low|split;[lia|exact Size]]].
Qed.

Lemma vector_origin_append {F}(en s t:state 64 F)ev l floor hp stop P entry rv:
mapped s ->frame_record ev ->has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->
gas_cell s ev 88=panSem.Word l ->floor<=w2n hp ->frame_log_storage s ev l hp P ->
vector_origin en s l floor hp ->heap_ptr_at t stop ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
vector_origin en t l floor stop.
Proof.
intros M Fe E Log L Low (data & n & c & H & Lim & V & Pos & Fit & Sl & Le & Span & _) O End Run.
pose proof Fe as(_ & Top & _);change scratchEnd with 2965299200 in Top.
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof V as(V0 & V8 & V16).
destruct(appended_log_header s t ev entry l data hp n c rv M H Lim Sl Pos Fit Span
ltac:(change(dimword 64)with 18446744073709551616;lia) Size E Log L V Run)as((H0 & _ & H16) & _).
destruct(log_append_growth s t ev l hp n c rv M E L V8 V16 Fit Size H Lim Run)as(top & Ptr & Gain).
unfold heap_ptr_at in Ptr,End;rewrite End in Ptr;injection Ptr as <-.
intros d cap D C Small.
rewrite H0 in D;injection D as <-.
destruct(n<?c)eqn:Spare.
- assert(H16':gas_cell t l 16=panSem.Word(n2w c))by exact H16.
assert(Ec:(n2w c:word 64)=n2w cap)by congruence.
apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by lia;subst cap.
destruct(O data c V0 V16 Small)as[Old|(Bound & Hi & Rest)];[now left|right;split;[exact Bound|split;[lia|exact Rest]]].
- assert(H16':gas_cell t l 16=panSem.Word(n2w(2*c)))by exact H16.
assert(Ec:(n2w(2*c):word 64)=n2w cap)by congruence.
apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by lia;subst cap.
right;split;[exact Low|split;[lia|split;[lia|]]].
destruct(N.eq_dec c 1)as[One|Big];[right|left;lia].
destruct(O data c V0 V16 ltac:(lia))as[(_ & Cap)|(_ & _ & N & _)];[now rewrite One in Cap|lia].
Qed.
End Qz20a8.

Module Qz20a9.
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

Import Qz18c7 Qz1bf8 Qz1bf7 Qzd4 Qz3 Qz1 Qz1893 Qz1899 Qz188a Qz189f Qz4a Qz18c6 Qzde Qz1376 Qz127b Qz1b29 Qz18 Qz1350 Qz5 Qz1368 Qz12c1 Qz63 Qz4f.
Import Qz1f51 Qz1c6e Qz159.
Import Qz20a8.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* P can contain the lookup layout, the witness cache, or both. *)
Definition log_guard {F}(en:state 64 F) ev rec l (floor:N)(P:word 64->Prop)(x:state 64 F):=
log_meter en ev rec l x /\
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\
FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
(forall a,P a ->memory x a=memory en a) /\
(forall i,i=112 \/i=168 \/i=176 ->gas_cell x ev i=gas_cell en ev i) /\
exists hp,floor<=w2n hp /\vector_origin en x l floor hp /\frame_log_storage x ev l hp P.

Lemma transfer_log_guard {F}(en x t:state 64 F)ev rec l floor P:
log_guard en ev rec l floor P x ->log_meter en ev rec l t ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->
(forall a,P a ->memory t a=memory x a) ->
(forall i,i=112 \/i=168 \/i=176 ->gas_cell t ev i=gas_cell x ev i) ->
(forall i,i=0 \/i=8 \/i=16 ->gas_cell t l i=gas_cell x l i) ->
(forall hp,heap_ptr_at x hp ->w2n hp<=scratchStart ->exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=scratchStart) ->
log_guard en ev rec l floor P t.
Proof.
intros(_ & B & T & Keep & Slots & hp & Low & Origin & St) Meter Bs Ts Mem K Header Grow.
pose proof St as(_ & _ & _ & H & Hi & _).
destruct(Grow hp H Hi)as(stop & Ptr & R).
split;[exact Meter|rewrite Bs,Ts;split;[exact B|split;[exact T|split]]].
- intros a A;rewrite Mem by assumption;auto.
- split;[intros i I;rewrite K by assumption;auto|].
exists stop;split;[lia|split].
+ exact(vector_origin_frame en x t l floor hp stop Origin (proj1 R) (fun i I=>Header i ltac:(tauto))).
+ exact(transfer_frame_log_storage x t ev l hp stop P P St Ptr R (fun _ A=>A) Header).
Qed.

Lemma append_guard {F}(en s t:state 64 F)ev rec l floor P entry rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->log_guard en ev rec l floor P s ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
log_guard en ev rec l floor P t.
Proof.
intros M Fe Gap E Log (Meter & B & T & W & Slots & hp & Low & Origin & St) Run.
pose proof Meter as((_ & _ & _ & L) & _).
pose proof Fe as(_ & Top & _).
destruct(append_frame_log s t ev entry l hp rv P M Top E Log L St Run)as(stop & Storage & _ & Growth & _ & Keep).
split;[exact(append_meter en s t ev rec l entry rv M Fe Gap E Log Meter Run)|].
rewrite(append_keeps_key s t _ (strlit "bs")(proj1 M)ltac:(cbn;tauto)Run),
(append_keeps_key s t _ (strlit "ts")(proj1 M)ltac:(cbn;tauto)Run).
split;[exact B|split;[exact T|split]].
- intros a A;rewrite Keep by(now left);auto.
- split.
2:{ exists stop;split;[lia|split;[|exact Storage]].
pose proof Storage as(_ & _ & _ & End & _).
exact(vector_origin_append en s t ev l floor hp stop P entry rv M Fe E Log L Low St Origin End Run). }
intros i I;rewrite<-(Slots i I);unfold gas_cell;apply Keep;right.
change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz20a9.

Module Qz20aa.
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

Import Qz2ef Qze6b Qz1f51 Qz1bf8 Qz1bf7 Qz165e Qzd4 Qz3 Qz1899 Qzf98 Qz4a Qzde Qz2c8 Qz1abc Qz1b26 Qz1b27 Qz1b2b Qz1b36 Qz18 Qz1374 Qz67 Qz1b1e Qz2ac Qz1011 Qz31e Qz81 Qz479 Qze3 Qz5 Qz1e Qz1895 Qz173 Qz4f.
Import Qz20a9 Qz1f52 Qz1577 Qz1576 Qze6c Qzdde Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Lemma log_guard_calls {F}(start en:state 64 F) ev rec l floor (P:word 64->Prop):
(forall a,P a ->w2n a+8<=floor) ->floor<=scratchStart ->
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,log_boundary f=true ->calls_here site f args ->
preserves_invocation(function_body guestFn_op_log)en(log_guard en ev rec l floor P)site f args.
Proof.
intros Below Bound Ms Root M Fe Gap site f args B Here x p ls rt r t At Guard Enter Body Fl.
pose proof Guard as(Meter & _).
pose proof Meter as((Sx & (Low & Own) & Pl & L) & Bf & Ba & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(log_meter_calls start en ev rec l Ms Root M Fe Gap site f args B Here x p ls rt r t At Meter Enter Body Fl)as Mt.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Own as(l0 & d & n & c & LL & _ & _ & Top & _);rewrite L in LL;injection LL as <-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Header:forall i,i<=16 ->w2n(l+n2w i)%w=w2n l+i)by(intros;apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Same:memory t=memory x /\globals t=globals x ->log_guard en ev rec l floor P t).
{ intros(Mem & G);eapply(transfer_log_guard en x t ev rec l floor P Guard Mt);try now rewrite G.
- intros;now rewrite Mem.
- intros;unfold gas_cell;now rewrite Mem.
- intros;unfold gas_cell;now rewrite Mem.
- intros h H R;exists h;unfold heap_ptr_at;rewrite G;split;[exact H|lia]. }
assert(Stack:stack_effect f=true ->log_guard en ev rec l floor P t).
{ intros Se.
destruct(stack_call_catalog_observation _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_ & Keys & Heap).
apply(transfer_log_guard en x t ev rec l floor P Guard Mt).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a A;apply Heap;specialize(Below a A);lia.
- intros i I.
assert(K:kept_class ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|intros j J E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in J;intuition lia]. }
assert(Bank:bank_apart x ev(ev+n2w i)%w).
{ intros base cap H T.
destruct(proj1 Sx)as(_ & _ & _ & base' & sp & cap' & fp & top & B1 & _ & B2 & _ & _ & _ & Fit & _).
rewrite H in B1;rewrite T in B2;injection B1 as <-;injection B2 as <-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(packet_stack_writer _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- intros i I;specialize(Header i ltac:(lia)).
assert(K:kept_class ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite Header,Off in E by(cbn in J;intuition lia);lia]. }
assert(Bank:bank_apart x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);lia. }
exact(proj2(proj2(packet_stack_writer _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- intros h H R;exists h;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);split;[exact H|lia]. }
apply member_name_in in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;reflexivity.
- exact(Same(reader_keep x t _ args p ls rt r log_reader_names(proj1 Mx)Enter Body)).
- apply Stack;reflexivity.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(safe_entry_no_err _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & Ptr & Grow & Hi & _ & Mem & G).
apply(transfer_log_guard en x t ev rec l floor P Guard Mt).
+ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|];[discriminate|reflexivity].
+ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|];[discriminate|reflexivity].
+ intros;rewrite Mem;reflexivity.
+ intros;unfold gas_cell;rewrite Mem;reflexivity.
+ intros;unfold gas_cell;rewrite Mem;reflexivity.
+ intros h H R;change(heap_ptr_at x h1)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists(heap_next h bytes);split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[|Ne];[reflexivity|contradiction Ne;reflexivity]|].
change scratchStart with (w2n heap_limit)in *;specialize(Grow R);lia.
- set(u:=set_locals ls(dec_clock x))in *.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u (proj1 Ms) Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Keys & Hz & Heap).
apply(transfer_log_guard en x t ev rec l floor P Guard Mt).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros a A;apply Heap;specialize(Below a A);lia.
+ intros i I;unfold gas_cell;apply Hz;[rewrite Off by lia;lia|..];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+ intros i I;unfold gas_cell;apply Hz;[rewrite Header by lia;lia|..];intro E;apply(f_equal w2n)in E;rewrite Header,Off in E by lia;lia.
+ intros h H R;exists h;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);split;[exact H|lia].
- exact(Same(reader_keep x t _ args p ls rt r static_check_reader(proj1 Mx)Enter Body)).
- apply Stack;reflexivity.
Qed.
End Qz20aa.

Module Qz20ab.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma log_meter_high {F}(en x t:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals x ->
(forall a,scratchStart<=w2n a ->memory t a=memory x a) ->
log_meter en ev rec l x ->log_meter en ev rec l t.
Proof.
intros Fe Gap G K ((Sx & Logs) & Buf & Arena & Obs & Gas).
pose proof(executing_stack_floor x ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(executing_stack_high_data x t ev rec Fe Gap G(fun a B=>K a ltac:(lia))Sx)as St.
destruct(frame_buffer_arenas x t ev Fe G K Buf Arena)as(Bt & At).
split;[split;[exact St|]|split;[exact Bt|split;[exact At|split]]].
- apply(watched_transfer x t ev rec l Fe Logs);[intros i I;apply K;rewrite Off by(cbn in I;intuition lia);lia|intros a H;apply K;lia].
- intros a A;rewrite K;[exact(Obs a A)|].
destruct A as([(i & H & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- refine(metered_fields en x t ev rec Gas St _);intros i H;apply K;rewrite Off by lia;lia.
Qed.

Lemma log_meter_body {F}(start en:state 64 F)ev rec l nt gas height:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word en(strlit "ntopics")nt ->w2n nt<=4 ->
active_child en ev ->guest_arenas en ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->w2n gas<=200000000 ->
preserves_phrase(function_body guestFn_op_log)en(log_meter en ev rec l)(function_body guestFn_op_log).
Proof.
intros Ms Root M Fe Gap Nt Bound Ev (hp & fp & sp & (H & _) & (_ & Hi & _)) Height G Gas.
assert(Al:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(log_body_rule_ev en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(log_meter_high en x y ev rec l Fe Gap (f_equal snd Eq)
(fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(log_meter_high en x y ev rec l Fe Gap Eq(fun a A=>Keep a(or_intror A))).
- exact(log_meter_calls start en ev rec l Ms Root M Fe Gap).
- intros x r y R Lx Run Flow.
destruct(reached_log_append en x y _ ev r M (proj1(proj1(proj1(proj1 Lx)))) R Run Flow)
as(u & z & entry & rv & E & Lg & Mu & Pre & Exec & Post).
assert(Lu:log_meter en ev rec l u)by(change(log_meter en ev rec l(state_frame u));rewrite Pre;exact Lx).
change(log_meter en ev rec l(state_frame y));rewrite Post;exact(append_meter en u z ev rec l entry rv Mu Fe Gap E Lg Lu Exec).
Qed.

Theorem log_meter_dispatch {F}(start a out:state 64 F) root stack ev rec tail l op gas height:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
bank_words a out ev rec /\len_aligned out ev /\spendable out ev<=spendable a ev.
Proof.
intros Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>bank_words a z ev rec /\metered_stack a z ev rec).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF(B & G);split;[exact(bank_words_data a x y ev rec(f_equal (@memory_globals _)SF)B)|exact(metered_data a x y ev rec(f_equal (@memory_globals _)SF)G)]. }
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
pose proof(log_meter_body start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz & _) & _ & _ & Oz & Wz).
split;[split;[exact Sz|intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem)]|].
exact(metered_chain a en zz ev rec (metered_data a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))) Wz). }
split;[exact(frame_call_banked a out ev rec _ Fetch M Fe Gap (fun z r E G=>proj1(Transfer z r E G))Call)|].
destruct(metered_dispatch a out ev rec _ Fetch M Fe Gap (fun z r E G=>proj2(Transfer z r E G))Call)as((_ & L) & B).
exact(conj L B).
Qed.
End Qz20ab.

Module Qz20ac.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma log_guard_frame {F}(en x t:state 64 F)ev rec l floor (P:word 64->Prop):
frame_record ev ->w2n rec+104<=w2n ev ->(forall a,P a ->w2n a+8<=floor) ->
globals t=globals x ->(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory t a=memory x a) ->
log_guard en ev rec l floor P x ->log_guard en ev rec l floor P t.
Proof.
intros Fe Gap Low G K Guard.
pose proof Fe as(Pf & Top & _);change scratchEnd with 2965299200 in Top.
pose proof Guard as(_ & _ & _ & _ & _ & hp & _ & _ & St).
pose proof St as(d & n & c & _ & _ & _ & _ & _ & Sl & Le & _).
apply(transfer_log_guard en x t ev rec l floor P Guard (log_meter_high en x t ev rec l Fe Gap G (fun a A=>K a(or_intror A))(proj1 Guard))).
- now rewrite G.
- now rewrite G.
- intros;apply K;left;auto.
- intros i I;unfold gas_cell;apply K;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold gas_cell;apply K;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros h H R;exists h;unfold heap_ptr_at;rewrite G;split;[exact H|lia].
Qed.

Lemma log_guard_body {F}(start en:state 64 F)ev rec l nt gas height hp (P:word 64->Prop):
heap_ptr_at en hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word en(strlit "ntopics")nt ->w2n nt<=4 ->
active_child en ev ->guest_arenas en ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->w2n gas<=200000000 ->
preserves_phrase(function_body guestFn_op_log)en(log_guard en ev rec l(w2n hp)P)(function_body guestFn_op_log).
Proof.
intros H Hi Below Ms Root M Fe Gap Nt Bound Ev Arena Height G Gas.
assert(Al:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(log_body_rule_ev en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(log_guard_frame en x y ev rec l _ P Fe Gap Below (f_equal snd Eq)
(fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(log_guard_frame en x y ev rec l _ P Fe Gap Below Eq Keep).
- exact(log_guard_calls start en ev rec l _ P Below Hi Ms Root M Fe Gap).
- intros x r y R Lx Run Flow.
destruct(reached_log_append en x y _ ev r M (proj1(proj1(proj1(proj1(proj1 Lx))))) R Run Flow)
as(u & z & entry & rv & E & Lg & Mu & Pre & Exec & Post).
assert(Lu:log_guard en ev rec l(w2n hp)P u)by(change(log_guard en ev rec l(w2n hp)P(state_frame u));rewrite Pre;exact Lx).
change(log_guard en ev rec l(w2n hp)P(state_frame y));rewrite Post;exact(append_guard en u z ev rec l _ P entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
End Qz20ac.

Module Qz20ad.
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
Import Qz20ac Qz1b29 Qz1983 Qz18c6 Qz1376 Qz188c Qz1044 Qzf0d Qz1372 Qz1682.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma log_counters op:160<=op<=164 ->counter_route(n2w op)=true.
Proof.
intros R;assert(op=160 \/ op=161 \/ op=162 \/ op=163 \/ op=164)by lia.
destruct H as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity.
Qed.

Definition log_heap (hp a:word 64):=w2n a+8<=w2n hp.

Lemma guarded_append_apart {F}(en x:state 64 F) ev rec tail l hp bs tx msg fence first owns:
runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp ->
packet_state en ev rec tail ->log_inv en hp bs tx msg owns ev rec tail l x ->
log_guard en ev rec l (w2n hp)(heap_frozen en hp bs tx msg owns tail)x ->
append_slot_apart en x ev hp bs tx msg owns tail.
Proof.
intros Rt H Pen ((_ & (Act & _) & _ & L) & _) (_ & _ & _ & _ & _ & h & _ & _ &
d & n & c & _ & _ & (Data & _ & Cap) & Pos & _ & _ & _ & End & Clear)
l0 data count cap Slot (D & _ & C) Fit Low.
rewrite L in Slot;injection Slot as <-.
rewrite Data in D;injection D as <-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64 /\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Cl).
destruct(proj2(Cl l d c L Data Cap (proj2 Small))Low (c-1)ltac:(lia))as((cursor & _ & Bound & Limit) & _).
change(w2n cursor<=scratchStart)in Limit;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.

Lemma log_packet_body {F}(start en:state 64 F) root stack ev rec tail l hp bs tx msg fence first owns nt gas height:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_log)en ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp ->
w2n hp<=scratchStart ->packet_state en ev rec tail ->
has_word en(strlit "ntopics")nt ->w2n nt<=4 ->active_child en ev ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->w2n gas<=200000000 ->
preserves_phrase(function_body guestFn_op_log)en
(fun x=>log_inv en hp bs tx msg owns ev rec tail l x /\ log_guard en ev rec l(w2n hp)(heap_frozen en hp bs tx msg owns tail)x)(function_body guestFn_op_log).
Proof.
intros Ms Root M N Rt H Hi Pen Nt Bound Ev Height G Gas.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Al:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
pose proof(heap_frozen_below en hp bs tx msg fence first owns ev rec tail Rt H Pen)as Below.
apply(log_body_rule_ev en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq D B (L & W);split;[exact(log_inv_same en x y root stack hp bs tx msg owns ev rec tail l N Eq D B L)|].
exact(log_guard_frame en x y ev rec l _ (heap_frozen en hp bs tx msg owns tail) Fe Gap Below (f_equal snd Eq)
(fun a _=>f_equal(fun m=>fst m a)Eq) W).
- intros x y Eq D B Keep (L & W);split;[exact(log_inv_frame en x y root stack hp bs tx msg fence first owns ev rec tail l N Rt H Pen Eq D B Keep L)|].
exact(log_guard_frame en x y ev rec l _ (heap_frozen en hp bs tx msg owns tail) Fe Gap Below Eq Keep W).
- intros site f args B Here x p ls rt r t At (L & W) Enter Body Fl;split.
+ exact(log_calls start en root stack ev rec tail l hp bs tx msg fence first owns (proj1 Ms) Root M N Rt H site f args B Here x p ls rt r t At L Enter Body Fl).
+ exact(log_guard_calls start en ev rec l _ (heap_frozen en hp bs tx msg owns tail) Below Hi Ms Root M Fe Gap site f args B Here x p ls rt r t At W Enter Body Fl).
- intros x r y R (L & Lx) Run Flow;split.
{ exact(log_append_inv en x y root stack ev rec tail l hp bs tx msg fence first owns r M N Rt H Pen R L
(guarded_append_apart en x ev rec tail l hp bs tx msg fence first owns Rt H Pen L Lx) Run Flow). }
destruct(reached_log_append en x y _ ev r M (proj1(proj1(proj1(proj1(proj1 Lx))))) R Run Flow)
as(u & z & entry & rv & E & Lg & Mu & Pre & Exec & Post).
assert(Lu:log_guard en ev rec l(w2n hp)(heap_frozen en hp bs tx msg owns tail) u)by(change(log_guard en ev rec l(w2n hp)(heap_frozen en hp bs tx msg owns tail)(state_frame u));rewrite Pre;exact Lx).
change(log_guard en ev rec l(w2n hp)(heap_frozen en hp bs tx msg owns tail)(state_frame y));rewrite Post;exact(append_guard en u z ev rec l _ (heap_frozen en hp bs tx msg owns tail) entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
End Qz20ad.

Module Qz20ae.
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
Import Qz20a8.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition log_footprint {F}(a z:state 64 F) ev rec (hp:word 64) (Q:word 64->Prop):=
startup_stack z ev rec /\
FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals a)(strlit "bs") /\
FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals a)(strlit "ts") /\
(forall c,Q c ->memory z c=memory a c) /\
(forall i,i=112 \/i=168 \/i=176 ->gas_cell z ev i=gas_cell a ev i) /\
exists stop,heap_ptr_at z stop /\aligned 3 stop /\w2n hp<=w2n stop<=scratchStart.

Theorem log_protected_dispatch {F}(start a out:state 64 F) root stack ev rec tail l op gas height (hp:word 64) (Q:word 64->Prop):
frame_log_storage a ev l hp Q ->
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_footprint a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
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
pose proof(executing_stack_floor a ev rec(proj1 Lx))as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal (@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal (@globals 64 F)End).
split;[exact(proj1(proj1(proj1(log_meter_dispatch start a out root stack ev rec tail l op gas height Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call))))|].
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
End Qz20ae.

Module Qz20af.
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
Import Qz1b29 Qzf0d Qz188c Qz20ad Qz20ae Qz1981 Qz1983 Qz1c18 Qz1b51 Qz1c1f Qz12d4 Qz1b42 Qz1044 Qz1376.
Import Qz20a8.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition scratch_log {F}(x:state 64 F):Prop:=
forall ev,active_child x ev ->forall l data,gas_cell x ev 88=panSem.Word l ->
gas_cell x l 0=panSem.Word data ->scratchStart<=w2n data.

Lemma scratch_log_storage {F}(s:state 64 F)ev rec tail l hp:
xinv ev rec tail l s ->heap_ptr_at s hp ->w2n hp<=scratchStart ->scratch_log s ->
frame_log_storage s ev l hp (log_heap hp).
Proof.
intros(((E & _) & _) & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l0 & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _) & _) & _ & L) H Hi Ready.
rewrite L in Slot;injection Slot as <-.
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
specialize(Ready ev E l data L (proj1 Vec)).
unfold log_heap;intros;lia.
Qed.

Theorem log_packet_dispatch_frozen {F}(start a out:state 64 F) root stack ev rec tail l op gas height bs tx msg fence first hp:
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
(forall en owns,state_frame en=state_frame a ->runtime_tables_owning en bs tx msg fence first owns ->
packet_state en ev rec tail ->frame_log_storage en ev l hp (heap_frozen en hp bs tx msg owns tail)) ->
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
rj_inv a ev rec tail l bs tx msg fence first out /\placed_frame_buffer out ev.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z /\placed_frame_buffer z ev).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (I & B);split;[exact(rj_frame x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(placed_frame_buffer(state_frame y)ev);rewrite SF;exact B. }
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
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite G;exact H).
pose proof(reserved_chain_mg a en _ _ _ _ _ _ Mem G Dom Be C)as(owns & Ren & Res).
pose proof(log_packet_body start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(log_inv_entry en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(heap_frozen en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init) Body Lf)as((Xz & Bfz & Baz & (Fz & Ff) & Kb & Kt & Dz & Bez & stop & Hst & Ast & Sp) & (_ & _ & _ & Oz & _) & _).
split;[split;[exact Xz|split]|exact Bfz].
- apply(chain_from_entry en zz hp stop bs tx msg fence first((ev,rec)::tail)owns Ren Res);[|exact Hen|exact Hst|exact Ast|exact Sp|exact Kb|exact Kt|exact Dz|exact Bez|exact Fz|exact Ff].
pose proof Pen as(ActE & TlE & _).
intros pp qq[E|I];[injection E as <- <-;exact ActE|exact(TlE pp qq I)].
- intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Pcl z u eq_refl (Transfer z _ Run eq_refl))as((Xu & Cu & Ou) & Bu).
assert(Mu:mapped u)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(caught_reserved a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(caught_handler_body u out exn(proj1 Mu)Er Handler)as(err & ls & z' & v & -> & Arg & Body & End).
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
change(placed_frame_buffer(state_frame out)ev);rewrite End.
exact(exception_buffer (set_locals ls(dec_clock u)) z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Body Bu).
Qed.

Theorem log_packet_dispatch {F}(start a out:state 64 F) root stack ev rec tail l op gas height bs tx msg fence first hp:
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->
frame_log_storage a ev l hp (log_heap hp) ->
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
rj_inv a ev rec tail l bs tx msg fence first out /\placed_frame_buffer out ev.
Proof.
intros C Storage.
pose proof Storage as(d & n & c & H & Hi & _).
refine(log_packet_dispatch_frozen start a out root stack ev rec tail l op gas height bs tx msg fence first hp C H Hi _).
intros en owns Eq Rt Pen.
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Eq;exact H).
assert(St:frame_log_storage en ev l hp (log_heap hp))by(change(frame_log_storage(state_frame en)ev l hp(log_heap hp));rewrite Eq;exact Storage).
destruct St as(data & count & cap & _ & _ & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;split;[exact Ptr|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros q Q;exact(Clear q (heap_frozen_below en hp bs tx msg fence first owns ev rec tail Rt Ptr Pen q Q)).
Qed.
End Qz20af.

Module Qz20b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2064 Qz2091 Qz205f Qz208f Qz133e Qz1f4d Qz8b7 Qz1b4 Qzf Qz1da Qz189a Qz31b Qzf46 Qz2e5.
Open Scope N_scope.

Section Coupled.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Read:=(read_remaining bs pl rows n bo arr tx log builder msg fence first head).
Local Abbreviation Pack:=(fun cut=>packet_writer_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Sep:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).

Definition earlier_heads cut:Prop:=
forall pre,driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<clock pre ->
Sep pre /\banked_buffer_head start pre /\joint_live bs pl rows n bo arr tx log builder msg fence first (dec_clock pre).

Definition coupled_steps lower:Prop:=
forall cut,lower<=cut ->earlier_heads cut ->Pack cut /\Read cut.

(* A step ending at cut may use all heads strictly above cut. No result of
   the current iteration is supplied to either preservation proof. *)
Theorem coupled_prefixes lower:
(forall cut,lower<=cut ->Pack cut ->
forall pre,driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<=clock pre ->
Sep pre /\banked_buffer_head start pre) ->
(forall cut,lower<=cut ->Read cut ->
forall pre,driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<=clock pre ->
read_head bs pl rows n bo arr tx log builder msg fence first (dec_clock pre)) ->
coupled_steps lower ->Pack lower /\Read lower.
Proof.
intros Packets Reads Steps.
assert(Ind:forall d cut,lower<=cut ->clock head<=cut+d ->Pack cut /\Read cut).
{ induction d as[|d IH]using N.peano_ind;intros cut Lo Bound;apply(Steps cut Lo);intros pre Prefix On High.
- pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached head pre Prefix));lia.
- assert(Next:lower<=cut+1)by lia.
assert(Time:cut+1<=clock pre)by lia.
destruct(IH (cut+1) Next ltac:(lia))as(W & R).
destruct(Packets _ Next W pre Prefix On Time)as(S & B).
exact(conj S(conj B(read_iteration start pre bs pl rows n bo arr tx log builder msg fence first
(Reads _ Next R pre Prefix On Time) B))). }
apply(Ind (clock head));lia.
Qed.
End Coupled.
End Qz20b0.

Module Qz20b1.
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
Import Qz5 Qz4a Qzd4 Qzde Qz134d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1364.
Import Qz1981 Qz1376.
Import Qz1f46 Qzf0d Qzc08 Qz1044 Qz1353 Qze97.
Import Qz1f47 Qz20ae Qz18c6 Qz1323 Qz1321 Qzc0c Qzf21 Qz12fe Qz1305 Qzef6 Qzf0c Qz1343 Qzeed Qzed2 Qzd65 Qz670 Qz6a5 Qz1 Qzebc Qz6f5.
Import ListNotations.

Lemma reserved_log_storage {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
full_packet s ev rec ->gas_cell s ev 88=panSem.Word l ->
reserved_log s bs tx msg fence first ev ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
frame_log_storage s ev l hp (lookup_layout_cell bs tx msg ((old++fresh)++warm)).
Proof.
intros(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l0 & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _) L Res Lay.
rewrite L in Slot;injection Slot as <-.
pose proof(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
pose proof Lay as(Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd).
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hp|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;specialize(Below a A);split;[exact Below|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & owns & Rt & O).
destruct(reserved_lookup_apart s bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.

Lemma log_read_post {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm:
indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
memaddrs t=memaddrs s ->be t=be s ->
log_footprint s t ev rec hp (lookup_layout_cell bs tx msg ((old++fresh)++warm)) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Layout0 (_ & (floor & R) & Links) Dom Byte (St & B & T & Keep & Slots & stop & Ht & Al & Bound).
pose proof(proj1 Layout0)as Layout.
destruct(indexed_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout0
Ht Al Bound B T Dom Byte Keep)as(_ & It).
split;[exact(conj St It)|split;[exact(proj1(proj1 It))|]].
destruct Layout as(_ & _ & _ & _ & _ & _ & Top & First & _ & _ & _ & _ & Warm & Group & _).
destruct(rollback_warm_members s hp floor ev msg old fresh warm a b _ Warm Group R Links)as(-> & _).

assert(P:forall r,List.In r [a;b] ->truncate_row s floor r ->truncate_row t floor r).
{ intros r Member Row;apply(truncate_row_segments s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)ev i=load_table(memory s)ev i)by(intros i J;unfold load_table;f_equal;exact(Slots i (or_intror J))).
assert(H:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i J;unfold load_table;f_equal;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa & Pb & Wa & Wb & Ra & Rb & Sep).
split;[exists floor;unfold child_access_rows;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto) Ra)(conj(P b ltac:(cbn;auto) Rb)Sep))))))|].
unfold child_message_links in *;rewrite !C,!H by auto;exact Links.
Qed.
End Qz20b1.

Module Qz20b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20b0 Qz20ae Qz20b1 Qz2092 Qz2064 Qz1f47 Qz8b7 Qz1c1f Qzd7b Qz1a9 Qz1b4 Qz3d1 Qz8b1 Qz127b Qz189a Qzf46 Qz1323 Qzf Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz5f7 Qz81 Qz54 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition log_ready {F}(s:state 64 F)bs tx msg fence first:Prop:=
forall ev,active_child s ev ->reserved_log s bs tx msg fence first ev.

Lemma log_read_head start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b (op:word 8):
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->lower<=cut ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->metered_head x) ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->cut<=clock b ->read_origin head a b ->
read_head bs pl rows n bo arr tx log builder msg fence first a ->
160<=w2n op<=164 ->log_ready a bs tx msg fence first ->
read_head bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros builder M Base U P Root Le Before Past At Fetch Run Time Origin Live Range Ready.
destruct Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
destruct Live as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buffer).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges pre a (Past pre Prefix On ltac:(lia)) Frame))as Span.
destruct(copy_cells a ev Buf Aa (Span ev E))as(H32 & H64 & Gas & Align & _).
destruct(lookup_layout_exists a _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & Layout).
pose proof Xa as(_ & (Act & _) & _ & L88).
pose proof(reserved_log_storage a ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L88 (Ready ev E) (proj1 Layout))as Storage.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(log_protected_dispatch start a b root stack ev rec tail l (w2n op) _ _ hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site) N Xa Buf Aa (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Run)as Protect.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(log_read_post a b ev rec bs pl rows n bo arr tx log builder msg fence first aa ak hp old fresh warm
Layout L Dom Byte Protect)as((St & Ib) & Lb).
split;[exact Ib|exists ev,rec,aa,ak;exact(conj Fr(conj Lo(conj Gap(conj St Lb))))].
Qed.
End Qz20b2.

Module Qz20b3.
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
Import Qz5 Qz4a Qzd4 Qzde Qz134d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1364.
Import Qz1981 Qz1376.
Import Qz1f46 Qzf0d Qzc08 Qz1044 Qz1353 Qze97.
Import Qz1f47 Qz20ae Qz18c6 Qz1323 Qz1321 Qzc0c Qzf21 Qz12fe Qz1305 Qzef6 Qzf0c Qz1343 Qzeed Qzed2 Qzd65 Qz670 Qz6a5 Qz1 Qzebc Qz6f5.
Import ListNotations.

Import Qz1b29 Qz1983 Qz188c Qz1377 Qz1828 Qz54 Qz159.

Definition log_tail_apart {F}(s:state 64 F) ev (tail:list(word 64*word 64)):Prop:=
forall l data cap,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->
forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->segment_apart data (8*cap) b len.

Lemma reserved_log_transfer {F}(s t:state 64 F)bs tx msg fence first ev:
state_frame t=state_frame s ->reserved_log s bs tx msg fence first ev ->
reserved_log t bs tx msg fence first ev.
Proof.
intros Eq Res l data cap Slot Data Cap Small Low.
assert(Mem:memory t=memory s)by exact(f_equal (@memory 64 F)Eq).
unfold gas_cell in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Res l data cap Slot Data Cap Small Low)as(Above & owns & Rt & O).
split;[exact Above|exists owns;split;[|exact O]].
apply(runtime_tables_heap_frame s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(state_frame t)a=memory s a);now rewrite Eq.
Qed.

Lemma reserved_frozen_log {F}(s:state 64 F)ev rec tail l bs tx msg fence first hp owns:
packet_state s ev rec tail ->gas_cell s ev 88=panSem.Word l ->
reserved_log s bs tx msg fence first ev ->log_tail_apart s ev tail ->
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
frame_log_storage s ev l hp (heap_frozen s hp bs tx msg owns tail).
Proof.
intros Pen L Res Tail Rt0 Hp Hi.
pose proof(heap_frozen_below s hp bs tx msg fence first owns ev rec tail Rt0 Hp Pen)as Below.
destruct(proj1 Pen)as(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l0 & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _).
rewrite L in Slot;injection Slot as <-.
exists data,count,cap;split;[exact Hp|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;specialize(Below a A);split;[exact Below|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct A as[(old & fresh & warm & L1 & L2 & L3 & Gr & A)|(p & r & b & len & I & Seg & Cell)].
2:{ specialize(Tail l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D p r b len I Seg).
unfold segment_apart in Tail;unfold contained_word in Cell;lia. }
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & own & Rt & O).
destruct(reserved_lookup_apart s bs tx msg fence first own data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
End Qz20b3.

Module Qz20b4.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition log_row_cell bs tx msg log L a:Prop:=
lookup_layout_cell bs tx msg L a \/contained_word log journal_bytes a.

Lemma log_rows_storage {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
full_packet s ev rec ->gas_cell s ev 88=panSem.Word l ->
reserved_log s bs tx msg fence first ev ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+journal_bytes<=w2n tx ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
(forall r,List.In r L ->apart_from(packet_allocations s ev)r) ->
frame_log_storage s ev l hp (log_row_cell bs tx msg log (L++(old++fresh)++warm)).
Proof.
intros Act Slot Res Lay After Ext Apart.
destruct(reserved_log_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act Slot Res Lay)as(data & count & cap & H & Hi & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
pose proof Lay as(_ & _ & _ & _ & TX & FM & MF & FH & _).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a [[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J].
- apply Clear;now left.
- apply Clear;right;now left.
- apply Clear;right;right;now left.
- apply in_app_or in I as[I|I].
2:{ apply Clear;right;right;right;exists r,b,len;auto. }
destruct(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))as(B & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg)as(_ & _ & End).
unfold contained_word in Cell;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Alloc:packet_allocations s ev data (8*cap)).
{ right;exists l,cap;exact(conj Slot(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Apart r I data _ b len Alloc Seg);unfold segment_apart in Apart;lia.
- unfold contained_word in J;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap Slot (proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & _);lia.
Qed.

Lemma log_rows_post {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
log_footprint s t ev rec hp (log_row_cell bs tx msg log (L++(old++fresh)++warm)) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters (_ & Bs & Ts & Keep & _ & stop & Pt & At & Span).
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
End Qz20b4.

Module Qz20b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz1682 Qz20ae Qz20ad Qz20b4 Qz2084 Qz1f47 Qz8b7 Qz189f Qz184e Qz200f Qz1f4a Qzd7b Qz1a9 Qz127b Qzd52 Qz18 Qz1374 Qz2c Qz81 Qz5 Qzc08 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Import ListNotations.


Definition joint_log_rows {F}(en:state 64 F) ev parent bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
exists L,floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
(forall r,List.In r L ->apart_from(packet_allocations en ev)r) /\
(forall r,List.In r L ->apart_from(packet_allocations en parent)r).

Theorem log_parent_effects {F}(start en u:state 64 F) root stack ev rec tail l op parent bs pl rows n bo arr tx log buf address msg fence first lo:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->
reserved_log en bs tx msg fence first ev ->w2n log+journal_bytes<=w2n tx ->
joint_log_rows en ev parent bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall b len,packet_allocations u parent b len ->packet_allocations en parent b len) ->
evaluate(frame_dispatch_call,en)=(None,u) ->
packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo.
Proof.
intros M Site Range Fetch Men N X Buf Arena Ready Res After (L & Rows & A & B) Back Call.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof X as(_ & (Act & _) & _ & L88).
pose proof(log_rows_storage en ev rec l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm L
Act L88 Res Lay After Ext A)as Storage.
destruct(copy_cells en ev Buf Arena (Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
pose proof(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof(dispatch_counter_frame en u _ Men Fetch (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
apply(packet_from_rows u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L).
- exact(log_rows_post en u ev rec bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp old fresh warm L
Rows Lay After Dom Be J Foot).
- intros r I b len c k Alloc;exact(B r I b len c k(Back b len Alloc)).
Qed.
End Qz20b5.

Module Qz20b6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz1682 Qz20ae Qz20ad Qz20af Qz2084 Qz2082 Qz8b7 Qz189f Qzd7b Qz1a9 Qz8b1 Qz127b Qzd52 Qz1b51 Qz18 Qz1374 Qz15b0 Qz2c Qz81 Qz1981 Qz5 Qz1e Qz159 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Import ListNotations.

Import Qz20b3 Qz1f47 Qz205b Qzd4 Qz1b29 Qz1983 Qz54 Qz1784.

Lemma log_reserved_effects {F}(start en u:state 64 F) root stack ev rec tail l op bs tx msg fence first:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->reserved_log en bs tx msg fence first ev ->
log_tail_apart en ev tail ->packet_prefix_owned en bs tx msg fence first ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
packet_prefix_owned u bs tx msg fence first.
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Res Tail (owns & Rt & Prefix) Call.
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_ & Pen & _ & L).
destruct(copy_cells en ev Buf Arena (Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
split.
- refine(log_packet_dispatch_frozen start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
intros x more Eq Rtx Px.
assert(Top:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Eq;exact Ptr).
assert(Lx:gas_cell x ev 88=panSem.Word l)by(change(gas_cell(state_frame x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:log_tail_apart x ev tail)by(change(log_tail_apart(state_frame x)ev tail);rewrite Eq;exact Tail).
exact(reserved_frozen_log x ev rec tail l bs tx msg fence first hp more Px Lx
(reserved_log_transfer en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi).
- pose proof(reserved_frozen_log en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as(_ & Bs & Ts & Keep & _ & stop & Top & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
exists owns;split;[|exact Prefix].
apply(reserved_tables_across_layout_frame en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
Qed.
End Qz20b6.

Module Qz20b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz2083 Qz20b3 Qz20b5 Qz20b2 Qz20b6 Qz2092 Qz205f Qz205d Qz205b Qz1f4d Qz1c1f Qz450 Qz1893 Qz188f Qz188a Qz189f Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz127b Qz23 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz1b65 Qz5d5 Qz5f7 Qz10 Qz1b42 Qz1afa Qz81 Qz54 Qz55 Qz1be6 Qz1981 Qze3 Qz5 Qz1e Qzc Qz3b9 Qz1375.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition root_log {F}(en:state 64 F)bs tx msg fence first:Prop:=
log_ready en bs tx msg fence first /\forall ev rec tail,current_chain en ev rec tail ->tail=[].


Definition prepared_log {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
log_ready en bs tx msg fence first /\
forall ev rec tail,current_chain en ev rec tail ->
log_tail_apart en ev tail /\
forall parent prev,List.In(parent,prev)tail ->
joint_log_rows en ev parent bs pl rows n bo arr tx log buf address msg fence first lo.




Lemma log_prepared_iteration input ctxt s0 k lower head x y j pc (b:word 8) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->
160<=w2n b<=164 ->
w2n log+journal_bytes<=w2n tx ->metered_head x ->prepared_log en bs pl rows n bo arr tx log buf address msg fence first lo ->Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Range After Meter (Res & Protected).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(meter_ranges x en Meter eq_refl))as Ready.
pose proof Live as(Rd & Witness & Sep).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(Protected ev rec tail (conj Ev(conj Cur(spill_chain_memory (dec_clock x) en ev rec _ eq_refl Spill))))as(Apart & Joint).
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame (dec_clock x) en (dec_clock x) root stack ev rec tail l bs tx msg fence first Nest eq_refl
(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen & Cen & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bx as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
pose proof(fun u (Site:reached Qz1e.entry_call start frame_dispatch_call en) =>
log_reserved_effects start en u root stack ev rec tail l (w2n b) bs tx msg fence first M Site Range Fetch
(path_mapped _ _ _ _ M Site) Nest Xen Cen Buf Arena Ready (Res ev(proj1(proj1(proj1 Xen)))) Apart
(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness))as Effects.
split.
2:{ apply(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E & R & _).
change(executing_stack_state en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
destruct(Effects u Site Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer). }
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(Effects u Site Call)as(((Xu & Cu & Ob) & _) & Owned).
assert(MG:memory_globals y=memory_globals u)by exact(f_equal(@memory_globals _)End).
assert(Cy:reserved_chain y bs tx msg fence first((ev,rec)::tail))
by exact(reserved_chain_mg u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(xinv_data u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:observed_equal(dec_clock x)y ev rec)by(intros a Cond;change(memory(state_frame y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(reserved_unchanged_chain start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(preserve_driver_chains start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(chain_determined y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(tail_separated_frame u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
intros parent prev I.
destruct(nested_records_above _ _ _ _ _ Nest parent prev I)as(Above & Fp).
assert(Hi:above_active_frame en u ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite frame_slot_offset in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(parked_allocations_high en u ev parent prev Hi Fp Above (proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
exact(log_parent_effects start en u root stack ev rec tail l (w2n b) parent bs pl rows n bo arr tx log buf address msg fence first lo
M Site Range Fetch (path_mapped _ _ _ _ M Site) Nest Xen Buf Arena Ready
(Res ev(proj1(proj1(proj1 Xen)))) After (Joint parent prev I) Back Call).
Qed.
End Qz20b7.

Module Qz20b8.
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
Import Qz20ad Qz20af Qz20b2 Qz20b1 Qz20b7 Qz20b4 Qz1efa Qz8b7 Qzd4 Qz189f Qz1684 Qz184e Qz1f4a Qz18c6 Qz3d1 Qz8b1 Qz1466 Qzd52 Qz1321 Qze99 Qz5 Qz670 Qzc08.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* A heap log can obstruct the frame only at a physical overlap with
   a segment of a registered inner table. No deletion-set premise. *)
Definition registered_log_overlap {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
exists ev l data cap prior L r b len,
active_child s ev /\gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 16=panSem.Word(n2w cap) /\cap<dimword 64 /\w2n data<scratchStart /\
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
registered_storage_table prior(table_address r) /\lo<=w2n(table_address r) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
List.In r L /\instance_segments r b len /\~segment_apart data (8*cap) b len.

Definition beacon_log_ready {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
scratch_log s \/
(log_ready s bs tx msg fence first /\
(~registered_log_overlap s bs pl rows n bo arr tx log buf address msg fence first lo \/
forall ev,active_child s ev ->exists L,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
forall r,List.In r L ->apart_from(packet_allocations s ev)r)).

(* A prepared non-root frame supplies a common witness for child and
   parent. At the root we can instead use the registered rows alone. *)
Definition beacon_log_residual {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
~beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo /\
(log_ready s bs tx msg fence first ->
registered_log_overlap s bs pl rows n bo arr tx log buf address msg fence first lo) /\
(prepared_log s bs pl rows n bo arr tx log buf address msg fence first lo ->
forall ev rec tail,current_chain s ev rec tail ->tail=nil).

Lemma log_residual {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:
~beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
beacon_log_residual s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros No;split;[exact No|split].
- intros R;destruct(classic(registered_log_overlap s bs pl rows n bo arr tx log buf address msg fence first lo))as[O|N].
+ exact O.
+ exfalso;apply No;right;split;[exact R|now left].
- intros(R & Parents) ev rec tail C;destruct tail as[|[parent prev] rest];[reflexivity|].
destruct(proj2(Parents ev rec _ C)parent prev(or_introl eq_refl))as(L & Rows & A & _).
exfalso;apply No;right;split;[exact R|right].
intros child H;unfold active_child in H;rewrite (proj1 C) in H;injection H as <-.
exists L;auto.
Qed.

Lemma beacon_log_storage {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
xinv ev rec tail l s ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
exists L hp old fresh warm,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
frame_log_storage s ev l hp (fun a=>log_row_cell bs tx msg log (L++(old++fresh)++warm)a \/w2n a+8<=w2n fence).
Proof.
intros builder X After (prior & (rn & L & State) & Floor) Ready.
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_ & (Act & _) & _ & L88).
destruct Ready as[Scratch|(Res & [ClearRows|Apart])].
- pose proof State as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _).
pose proof Lay as(H & _ & Max & BT & TF & FM & MF & FH & _).
exists L,hp,old,fresh,warm;split;[exists prior;split;[exists rn;exact State|exact Floor]|split;[exact Lay|]].
destruct(scratch_log_storage s ev rec tail l hp X H Max Scratch)as(data & count & cap & Pt & Hi & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
intros a Case;apply Clear;unfold log_heap.
destruct Case as[[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J]|U];unfold contained_word in *;try lia.
destruct(proj1(proj1(Ext hp old fresh warm Lay))r I)as((Base & _ & Wide & Rep) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg);lia.
- destruct(registered_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L State))Floor)))as(items & Rows & Registered).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(_ & _ & _ & _ & TF & FM & MF & FH & _).
exists items,hp,old,fresh,warm;split;[exact Rows|split;[exact Lay|]].
specialize(Res ev E).
destruct(reserved_log_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L88 Res Lay)as(data & count & cap & Pt & Hi & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
assert(Above:w2n fence<=w2n data).
{ destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap L88 (proj1 Vec)(proj2(proj2 Vec))Small D)as(A & _);lia. }
intros a [[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J]|U].
+ apply Clear;now left.
+ apply Clear;right;now left.
+ apply Clear;right;right;now left.
+ apply in_app_or in I as[I|I].
2:{ apply Clear;right;right;right;exists r,b,len;auto. }
destruct(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))as(B & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg)as(_ & _ & End).
unfold contained_word in Cell;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Registered r I)as(LowR & pri & R & Reg).
destruct(classic(segment_apart data (8*cap)b len))as[A|Bad];[unfold segment_apart in A;lia|].
exfalso;apply ClearRows;exists ev,l,data,cap,pri,items,r,b,len.
exact(conj E(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D
(conj R(conj Reg(conj LowR(conj Rows(conj I(conj Seg Bad)))))))))))).
+ unfold contained_word in J;lia.
+ lia.
- destruct(Apart ev E)as(items & Rows & Sep).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(_ & _ & _ & _ & TF & FM & MF & FH & _).
exists items,hp,old,fresh,warm;split;[exact Rows|split;[exact Lay|]].
specialize(Res ev E).
destruct(log_rows_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items
Act L88 Res Lay After Ext Sep)as(data & count & cap & Pt & Hi & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
intros a [Cell|Below];[exact(Clear a Cell)|].
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap L88 (proj1 Vec)(proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia) D)as(Above & _);lia.
Qed.
End Qz20b8.

Module Qz20b9.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_reads input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
let P:=fun s=>rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End Qz20b9.

Module Qz20ba.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz2064 Qz20b9 Qz1c5c Qz1a9 Qz165f Qz2c Qz130c Qzf28 Qz54 Qz1da Qz1b3.
Local Opaque dispatcher.

Import Qzc Qz10 Qze92 Qz2ee Qzf27 Qz1f02 Qz1cfc.
Lemma updated_handler_rows {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->exists a b,linked_frame_state z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->
evaluate(frame_dispatch_call,s)=(None,t) ->exists a b,linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(a & b & Pre);exists a,b;exact(linked_frame_transfer z (set_locals (locals s) z) ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre).
- destruct(Transfer z _ Run eq_refl)as(a & b & Pre);exists a,b.
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(linked_frame_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(linked_frame_transfer u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(exception_linked_memory entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.

Theorem simple_dispatch_reads {F} root(start s t:state 64 F) op ev rec bs pl rows n bo arr tx log builder msg fence first a b:
List.In op simple_ops ->reached root start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let P:=fun x=>indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first /\
linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b in
let Q:=fun x=>indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first /\
exists aa ak,linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first aa ak in
P s ->
(forall h y r,reached root start (function_body(simple_decl op))h ->
state_frame h=state_frame s ->P h ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->Q y) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Byte Site Fetch M Fr Lo Gap P Q Live Body Call.
pose proof(reached_dispatch_entry root start s t _ (proj1 M) Site Fetch Call)as At.
set(en:=dispatch_entry s(n2w op))in *.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Move:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y Eq (Ix & L);exact(conj(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first Eq Ix)
(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)). }
assert(Post:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y Eq (Ix & aa & ak & L);split;[exact(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first Eq Ix)|].
exists aa,ak;exact(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Eq L). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen root start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop At Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Post y z Fin(Body h y _ Visit Eq (Move s h Eq Live) Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen root start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop At Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Post y z Fin(Body h y _ Visit Eq (Move s h Eq Live) Eval eq_refl)). }
split.
- exact(proj2(indexed_handler_frame_call s t ev rec _ bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Lo Gap
(proj1 Live)(fun z r Run Good=>proj1(Transfer z r Run Good))Call)).
- destruct(updated_handler_rows s t ev rec _ bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Lo Gap
(fun z r Run Good=>proj2(Transfer z r Run Good))Call)as(aa & ak & G).
exists ev,rec,aa,ak;exact(conj Fr(conj Lo(conj Gap G))).
Qed.

Theorem selfbalance_dispatch_reads input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(forall h,reached main sys body h ->state_frame h=state_frame s ->w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
refine(simple_dispatch_reads main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b
(or_introl eq_refl) At Fetch Ms Fr Lo Gap (conj(conj St Ix)(conj St L)) _ Call).
intros h y r Site Eq ((_ & Ih) & _ & Lh) Run Good.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
destruct(selfbalance_reads input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys Site U V Time Floor Order N Lim Ch Th (TK h Site Eq)
(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)) Run Good)as(Jy & Iy & Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists a,b;exact(conj Sy Ly)].
Qed.

Import Qz1d05 Qze68 Qze6a Qze6b Qzc14.
Lemma account_charge_checked:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem account_dispatch_reads input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(simple_dispatch_reads main sys s t op ev rec bs pl rows n bo arr tx log builder msg fence first a b
Byte At Fetch Ms Fr Lo Gap (conj(conj St Ix)(conj St L)) _ Call).
intros h y r Site Eq ((_ & Ih) & LF) Run Good.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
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
split;[exact(conj(proj1 Ly)Iy)|exists aa,ak;exact Ly].
Qed.
End Qz20ba.

Module Qz20bb.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qzf6c Qz701 Qz18e Qze6b Qz1984 Qz1b27 Qz185 Qz1af7 Qz173 Qz4c6 Qz4b5 Qz4f5 Qz12fe.

Import Qz1eff Qz1f00 Qz1efd Qze05 Qz477 Qzc14 Qze68 Qze6a Qz450 Qz129a Qz186f Qz1c5b Qze99.

Import Qz1f02 Qz1f03 Qze89 Qz12d2 Qz127b.
Import Qz1f04 Qz1f05 Qz1f01 Qzf98 Qz12c1 Qz1cc1.
Definition copy_extend:prog 64:=panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1 (panLang.Var Local(strlit "x"))].
Lemma copy_extend_stops {F}(s t:state 64 F)o:mapped s ->evaluate(copy_extend,s)=(Some o,t) ->finish_or_error(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free evm_quiet_fn copy_extend=true)by(vm_compute;reflexivity).
exact(evm_free_sound(copy_extend,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.


Import Qzfb0 Qz1bf7 Qz1bf8 Qz1abc.
Theorem copy_lookup_reads input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_frame_buffer t ev /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_reads input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Root Buf Bh U P Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & Gx & Addr & Rx & F)].
{ left;exact Done. }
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
assert(Inside:reached Qz1e.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj Gu(conj Tail(eq_trans F Ft)))]]].
Qed.
End Qz20bb.

Module Qz20bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c Qzde Qz4a Qzd4 Qz8b1.
Open Scope N_scope.
Import Parameters.
Import Qz18.
Import Qz8c.
Import Qz31e Qz120 Qzdb.
Import Qzfc9 Qz149 Qz3d2 Qzfbe Qzfbd Qzfa9 Qzf98 Qzfbb.
Import Qze77 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzf9e Qz1011 Qz101e.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qz1bcc Qz1f07 Qz127b Qz6f5 Qzd7b.
(* XccBulk.xcc_window stops at the continuation record. Here both endpoints
   must lie inside the logical frame buffer, including after growth. *)
Theorem copy_logical_span {F}(e u:state 64 F) q args(ev mem cur cap fp sp gas sp0:word 64):
mapped e ->frame_record ev ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->
gas_cell e ev 16=panSem.Word sp0 ->gas_cell e ev 24=panSem.Word mem ->gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 40=panSem.Word cap ->
gas_cell e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->
FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n cur<=w2n cap ->w2n sp+64<=w2n ev ->
xkeep(function_body guestFn_op_extcodecopy)e ev ->
lreach(function_body guestFn_op_extcodecopy)e q u ->calls_here q(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args.
Proof.
intros M Fr Ev S16 M24 M32 M40 M64 Gb Al Fp Sp Lm Lf Lc Lsp KW R Here Buf.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
pose proof(lr0(function_body guestFn_op_extcodecopy)e)as P.
unfold function_body in R;cbn[guestFn_op_extcodecopy body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_op_extcodecopy)e bd e)in P end.
(* av := stack_pop() *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & En1 & E1 & Sh1 & P1 & R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "av")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1 & S1 & G1).
set(s1:=set_var _ _ _)in R1,P1,W1,S1.
assert(Gs1:gas_cell s1 ev 64=panSem.Word gas)by(unfold gas_cell,s1;cbn[memory set_var set_locals];rewrite G1;exact M64).
(* addr := to_address_masked(av) *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & En2 & E2 & Sh2 & P2 & R2)];[notsite Here|].
pose proof(KW _ _ _ _ b2 ls2 rt2 v2 z2 P1(conj eq_refl eq_refl)(or_introl eq_refl)En2 E2)as K2.
destruct(W_writer ev mem cur cap _ s1 b2 ls2(strlit "addr")v2 z2 W1 E2 K2)as(W2 & S2 & Gs2 & Key2).
set(s2:=set_var _ _ _)in R2,P2,W2,S2,Gs2.
rewrite S1 in S2;rewrite Gs1 in Gs2.
assert(Ev2:FLOOKUP(globals z2)(strlit "ev")=Some(ValWord ev))by(rewrite Key2 by(left;reflexivity);exact Ev).
assert(Fp2:FLOOKUP(globals z2)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Key2 by(right;left;reflexivity);exact Fp).
assert(Sp2:FLOOKUP(globals z2)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Key2 by(right;right;reflexivity);exact Sp).
(* mstart, cstart, size := stack_pop() *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & En3 & E3 & Sh3 & P3 & R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "mstart")v3 z3 _ W2 Fr Ev2 S2 En3 E3)as(W3 & S3 & G3).
destruct(shape_is_quad v3 Sh3)as(a & b & c & d & ->).
set(s3:=set_var _ _ _)in R3,P3,W3,S3.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & En4 & E4 & Sh4 & P4 & R4)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s3 b4 ls4 rt4(strlit "cstart")v4 z4 _ W3 Fr Ev2 S3 En4 E4)as(W4 & S4 & G4).
set(s4:=set_var _ _ _)in R4,P4,W4,S4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & En5 & E5 & Sh5 & P5 & R5)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s4 b5 ls5 rt5(strlit "size")v5 z5 _ W4 Fr Ev2 S4 En5 E5)as(W5 & S5 & G5).
destruct(shape_is_quad v5 Sh5)as(h & i & j & k & ->).
set(s5:=set_var _ _ _)in R5,P5,W5,S5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d)).
{ unfold s5;rewrite cont_key by discriminate;unfold s4;rewrite cont_key by discriminate;unfold s3;exact(cont_here _ _ _ _). }
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5;exact(cont_here _ _ _ _)).
assert(La5:FLOOKUP(locals s5)(strlit "addr")=Some v2).
{ unfold s5;rewrite cont_key by discriminate;unfold s4;rewrite cont_key by discriminate;unfold s3;rewrite cont_key by discriminate;unfold s2;exact(cont_here _ _ _ _). }
assert(Gs5:gas_cell s5 ev 64=panSem.Word gas).
{ unfold gas_cell,s5;cbn[memory set_var set_locals];rewrite G5;unfold s4;cbn[memory set_var set_locals];rewrite G4;
unfold s3;cbn[memory set_var set_locals];rewrite G3;exact Gs2. }
assert(Dsat:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
(* n := sat_word(size) *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(-> & _)|(b6 & ls6 & rt6 & v6 & z6 & En6 & E6 & Sh6 & P6 & R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "sat_word")_ b6 ls6 rt6(strlit "n")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6 & Mz6).
destruct(entry_locals s5 _ _ b6 ls6 rt6 _ _ _[quad h i j k](proj1 W5)Dsat En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz5;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad h i j k]))(dec_clock s5)))(strlit "v")=Some(call_value h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z6 h i j k v6 FLv E6)as ->.
set(s6:=set_var _ _ _)in R6,P6,W6.
(* w := words_of(n) *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P6 R6)as[(-> & _)|(b7 & ls7 & rt7 & v7 & z7 & En7 & E7 & Sh7 & P7 & R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "words_of")_ b7 ls7 rt7(strlit "w")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7 & Mz7).
destruct v7 as[[wv]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,P7,W7.
assert(Lm7:FLOOKUP(locals s7)(strlit "mstart")=Some(quad a b c d))by(unfold s7,s6;rewrite !cont_key by discriminate;exact Lm5).
assert(Lz7:FLOOKUP(locals s7)(strlit "size")=Some(quad h i j k))by(unfold s7,s6;rewrite !cont_key by discriminate;exact Lz5).
assert(Ln7:FLOOKUP(locals s7)(strlit "n")=Some(ValWord(saturated_operand h i j k)))by(unfold s7;rewrite cont_key by discriminate;unfold s6;exact(cont_here _ _ _ _)).
(* x := extend_memory_cost1(mstart,size) *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P7 R7)as[(-> & _)|(b8 & ls8 & rt8 & v8 & z8 & En8 & E8 & Sh8 & P8 & R8)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s7(strlit "extend_memory_cost1")_ b8 ls8 rt8(strlit "x")v8 z8 W7 ltac:(vm_compute;reflexivity)En8 E8)as(W8 & Mz8).
destruct(entry_locals s7 _ _ b8 ls8 rt8 _ _ _[quad a b c d;quad h i j k](proj1 W7)Dc1 En8 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm7,Lz7;reflexivity))as(-> & ->).
pose proof E8 as Q8;apply quote_one_size in Q8;[|exact(proj1 W7)];destruct Q8 as(fee & dl & -> & Bd).
assert(Cov:fee<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl).
{ destruct W7 as(C7 & M7 & G7 & C24 & C32 & C40).
refine(single_range_fits _ z8 ev cur a b c d h i j k fee dl(M7:mapped(set_locals _(dec_clock s7)))Fr _ C32 Al _ _ E8);
[unfold active_child;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev2|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s8:=set_var _ _ _)in R8,P8,W8.
assert(Gs8:gas_cell s8 ev 64=panSem.Word gas).
{ unfold gas_cell,s8;cbn[memory set_var set_locals];rewrite Mz8;unfold s7;cbn[memory set_var set_locals];rewrite Mz7;
unfold s6;cbn[memory set_var set_locals];rewrite Mz6;exact Gs5. }
(* acc := access_gas_cost(addr) *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P8 R8)as[(-> & _)|(b9 & ls9 & rt9 & v9 & z9 & En9 & E9 & Sh9 & P9 & R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "access_gas_cost")_ b9 ls9 rt9(strlit "acc")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9 & Mz9).
destruct v9 as[[accv]|fs9|nm9 fs9];try discriminate Sh9.
set(s9:=set_var _ _ _)in R9,P9,W9.
assert(Lc9:FLOOKUP(locals s9)(strlit "acc")=Some(ValWord accv))by(unfold s9;exact(cont_here _ _ _ _)).
assert(Lw9:FLOOKUP(locals s9)(strlit "w")=Some(ValWord wv))by(unfold s9,s8;rewrite !cont_key by discriminate;unfold s7;exact(cont_here _ _ _ _)).
assert(Lx9:FLOOKUP(locals s9)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s9;rewrite cont_key by discriminate;unfold s8;exact(cont_here _ _ _ _)).
assert(Gs9:gas_cell s9 ev 64=panSem.Word gas)by(unfold gas_cell,s9;cbn[memory set_var set_locals];rewrite Mz9;exact Gs8).
(* cost := add_sat(acc+100+3w, x.0) *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P9 R9)as[(-> & _)|(b10 & ls10 & rt10 & v10 & z10 & En10 & E10 & Sh10 & P10 & R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "cost")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10 & Mz10).
assert(Dadd:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En10 as(vs10 & A10 & _ & _).
pose proof A10 as A10o;cbn[extra.OPT_MMAP eval]in A10;rewrite Lc9,Lw9,Lx9 in A10;cbn in A10.
destruct(entry_locals s9 _ _ b10 ls10 rt10 _ _ _ vs10(proj1 W9)Dadd En10 A10o)as(-> & ->).
injection A10 as <-.
lazymatch type of E10 with evaluate(_,?en)=_=>set(aen:=en)in E10 end.
assert(Hb:has_word aen(strlit "b")fee)by(unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,has_word aen(strlit "a")xa)by(eexists;unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa & Ha).
destruct v10 as[[tot]|fs10|nm10 fs10];try discriminate Sh10.
set(s10:=set_var _ _ _)in R10,P10,W10.
assert(Gs10:gas_cell s10 ev 64=panSem.Word gas)by(unfold gas_cell,s10;cbn[memory set_var set_locals];rewrite Mz10;exact Gs9).
(* charge_gas(cost) *)
destruct(tseq _ _ _ _ _ _ _ P10 R10)as[(-> & _)|[Rl|(w11 & E11 & P11 & R11)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E11)as(b11 & ls11 & rt11 & v11 & z11 & En11 & Eb11 & ->).
assert(Dcg:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(entry_locals s10 _ _ b11 ls11 rt11 _ _ _[ValWord tot](proj1 W10)Dcg En11 ltac:(cbn[extra.OPT_MMAP eval];unfold s10;rewrite cont_here;reflexivity))as(-> & ->).
lazymatch type of Eb11 with evaluate(_,?en)=_=>set(gen:=en)in Eb11 end.
destruct W10 as(C10 & M10 & G10 & C24_10 & C32_10 & C40_10).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G10;exact Ev2).
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ apply(frame_slot_read gen ev 64 gas EvG);[exact(scalar_frame_access gen ev 64(M10:mapped gen)Fr ltac:(lia)eq_refl)|exact Gs10]. }
destruct(charge_gas_debit gen z11 ev gas tot v11 EvG Amt Ld Eb11)as(after & _ & Debit).
assert(Fin:fee<>gas_ceiling_word).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;change(w2n gas_ceiling_word)with 18446744073709551615 in Debit;lia.
- destruct(nonsaturated_add_extent aen z10 xa gas_ceiling_word(ValWord tot)Ha Hb E10 NE)as(sum & Es & Ex);injection Es as <-.
change(w2n gas_ceiling_word)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(charge_gas_frame gen z11 ev v11 EvG Eb11)as(Gz11 & Mz11).
set(s11:=set_locals(locals s10)z11)in R11,P11.
assert(W11:Wst ev mem cur cap(globals z2)s11).
{ split;[unfold s11;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb11);exact C10|].
split;[exact(mapped_preserved _ _ _ _ Eb11(M10:mapped gen))|].
split;[unfold s11;cbn[globals set_locals];rewrite Gz11;exact G10|].
unfold gas_cell,s11;cbn[memory set_locals];rewrite !Mz11 by(apply NO;lia);repeat split;assumption. }
assert(Lx11:FLOOKUP(locals s11)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s11,s10;cbn[set_locals locals];rewrite cont_key by discriminate;exact Lx9).
(* warm_after_charge(addr,acc) *)
destruct(tseq _ _ _ _ _ _ _ P11 R11)as[(-> & _)|[Rl|(w12 & E12 & P12 & R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12 & ls12 & rt12 & v12 & z12 & En12 & Eb12 & ->).
pose proof(KW _ _ _ _ b12 ls12 rt12 v12 z12(lrs _ _ _ _ _ _ P11(l_seql _ _ _))(conj eq_refl eq_refl)(or_intror(or_introl eq_refl))En12 Eb12)as K12.
destruct(W_stmt ev mem cur cap _ s11 b12 ls12 v12 z12 W11 Eb12 K12)as(W12 & _ & Key12).
set(s12:=set_locals(locals s11)z12)in R12,P12,W12.
assert(Ev12:FLOOKUP(globals z12)(strlit "ev")=Some(ValWord ev))by(rewrite Key12 by(left;reflexivity);exact Ev2).
assert(Fp12:FLOOKUP(globals z12)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Key12 by(right;left;reflexivity);exact Fp2).
assert(Sp12:FLOOKUP(globals z12)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Key12 by(right;right;reflexivity);exact Sp2).
assert(Lx12:FLOOKUP(locals s12)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s12;cbn[set_locals locals];exact Lx11).
(* extend_memory(x.1) *)
destruct(tseq _ _ _ _ _ _ _ P12 R12)as[(-> & _)|[Rl|(w13 & E13 & P13 & R13)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E13)as(b13 & ls13 & rt13 & v13 & z13 & En13 & Eb13 & ->).
assert(Dem:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(entry_locals s12 _ _ b13 ls13 rt13 _ _ _[ValWord dl](proj1 W12)Dem En13 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx12;reflexivity))as(-> & ->).
lazymatch type of Eb13 with evaluate(_,?en)=_=>set(een:=en)in Eb13 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v13),z13))in Eb13;rewrite expand_is in Eb13.
destruct W12 as(C12 & M12 & G12 & C24_12 & C32_12 & C40_12).
assert(Ge:globals een=globals z12)by exact G12.
destruct(fmi_caller_bound mem cur cap fp sp dl Lm Lf ltac:(change scratchEnd with 2965299200;lia)Lc ltac:(lia))as(Bl & Bc).
destruct(em_run_len een z13 ev mem cur cap dl fp sp v13 C12 ltac:(rewrite Ge;exact Ev12)
ltac:(unfold een,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
C24_12 C32_12 C40_12 ltac:(rewrite Ge;exact Fp12)ltac:(rewrite Ge;exact Sp12)Lm Lf Lc Lsp ltac:(lia)Bl Bc Eb13)
as(len' & cap' & fp' & T24 & T32 & _ & _ & _ & Te & _ & _ & _ & ->).
set(s13:=set_locals(locals s12)z13)in R13,P13.
assert(C13:code s13=guest_table)by(unfold s13;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb13);exact C12).
(* code := ext_code_of(addr) *)
destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> & _)|(b14 & ls14 & rt14 & v14 & z14 & En14 & E14 & Sh14 & P14 & R14)];[notsite Here|].
pose proof(KW _ _ _ _ b14 ls14 rt14 v14 z14 P13(conj eq_refl eq_refl)(or_intror(or_intror eq_refl))En14 E14)as(Kc14 & Kg14).
set(s14:=set_var _ _ _)in R14,P14.
assert(C14:code s14=guest_table)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C13).
assert(Ln14:FLOOKUP(locals s14)(strlit "n")=Some(ValWord(saturated_operand h i j k))).
{ unfold s14;rewrite cont_key by discriminate;unfold s13,s12,s11;cbn[set_locals locals];unfold s10,s9,s8;rewrite !cont_key by discriminate;exact Ln7. }
assert(Lm14:FLOOKUP(locals s14)(strlit "mstart")=Some(quad a b c d)).
{ unfold s14;rewrite cont_key by discriminate;unfold s13,s12,s11;cbn[set_locals locals];unfold s10,s9,s8;rewrite !cont_key by discriminate;exact Lm7. }
(* if n<>0: ms := sat_word(mstart); cs := sat_word(cstart); buffer_read *)
destruct(tseq _ _ _ _ _ _ _ P14 R14)as[(-> & _)|[Rl|(w15 & E15 & P15 & R15)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R15)as[(-> & _)|[Rl|(w16 & _ & Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply lreach_leaf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_if _ _ _ _ _ _ Rl)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rb)as[(-> & _)|(b16 & ls16 & rt16 & v16 & z16 & En16 & E16 & Sh16 & R16)];[notsite Here|].
destruct(entry_locals s14 _ _ b16 ls16 rt16 _ _ _[quad a b c d]C14 Dsat En16 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm14;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad a b c d]))(dec_clock s14)))(strlit "v")=Some(call_value a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z16 a b c d v16 FLm E16)as ->.
destruct(reader_keep s14 z16(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En16 E16)as(Mz16 & Gz16).
set(s16:=set_var(strlit "ms")_ _)in R16.
assert(C16:code s16=guest_table)by(unfold s16;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E16);exact C14).
destruct(lreach_deccall _ _ _ _ _ _ _ _ R16)as[(-> & _)|(b17 & ls17 & rt17 & v17 & z17 & En17 & E17 & Sh17 & R17)];[notsite Here|].
destruct(reader_keep s16 z17(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C16 En17 E17)as(Mz17 & Gz17).
apply lreach_plain2 in R17;destruct R17 as(-> & ->).
set(u:=set_var(strlit "cs")v17(set_locals(locals s16)z17)).
assert(NZ:saturated_operand h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln14,Z in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
assert(U24:gas_cell u ev 24=panSem.Word mem).
{ unfold gas_cell,u;cbn[memory set_var set_locals];rewrite Mz17;unfold s16;cbn[memory set_var set_locals];rewrite Mz16;
unfold s14;cbn[memory set_var set_locals];rewrite Kc14 by lia;unfold s13;cbn[memory set_locals];exact T24. }
assert(U32:gas_cell u ev 32=panSem.Word(cur+dl)%w).
{ unfold gas_cell,u;cbn[memory set_var set_locals];rewrite Mz17;unfold s16;cbn[memory set_var set_locals];rewrite Mz16;
unfold s14;cbn[memory set_var set_locals];rewrite Kc14 by lia;unfold s13;cbn[memory set_locals];exact T32. }
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)).
{ unfold u;cbn[globals set_var set_locals];rewrite Gz17;unfold s16;cbn[globals set_var set_locals];rewrite Gz16;
unfold s14;cbn[globals set_var set_locals];rewrite Kg14 by(left;reflexivity);unfold s13;cbn[globals set_locals];exact Te. }
assert(Lnu:FLOOKUP(locals u)(strlit "n")=Some(ValWord(saturated_operand h i j k)))by(unfold u;rewrite cont_key by discriminate;unfold s16;rewrite cont_key by discriminate;exact Ln14).
assert(Lmu:FLOOKUP(locals u)(strlit "ms")=Some(ValWord(saturated_operand a b c d)))by(unfold u;rewrite cont_key by discriminate;unfold s16;exact(cont_here _ _ _ _)).
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[calls_here]in Here;destruct Here as[_ Ea];subst args.
intros vs o sz Av N4 N3.
destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3 & Y3 & Ea3);rewrite N3 in Y3;injection Y3 as <-.
destruct(mmap_nth _ _ _ 4 _ Av eq_refl)as(y4 & Y4 & Ea4);rewrite N4 in Y4;injection Y4 as <-.
cbn[eval]in Ea3;rewrite Lnu in Ea3;injection Ea3 as <-.
destruct(add_inputs _ _ _ _ Ea4)as(aa1 & bb1 & L1 & B1 & Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem Evu L1 U24)as Ha1;injection Ha1 as ->.
cbn[eval]in B1;rewrite Lmu in B1;injection B1 as <-.
change(placed_frame_buffer u ev)in Buf.
destruct Buf as(endptr & _ & _ & Cap & Roof).
assert(Mem:load_table(memory u)ev 24=mem)by(rewrite load_cell_word in U24;now injection U24).
assert(Len:load_table(memory u)ev 32=(cur+dl)%w)by(rewrite load_cell_word in U32;now injection U32).
rewrite Mem,Len in *.
assert(Sum:w2n(mem+saturated_operand a b c d)%w=w2n mem+w2n(saturated_operand a b c d)).
{ apply wadd;pose proof(w2n_lt endptr);change(dimword 64)with 18446744073709551616 in *;lia. }
rewrite Sum;lia.
Qed.
End Qz20bc.

Module Qz20bd.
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
Import Qz2c8 Qz31e Qz5 Qz3 Qz81 Qze1 Qz318 Qz1adb Qz61c Qz1010 Qz8b1.
Import Qz1adc Qz1f07 Qz1f04 Qze3.
Definition extcopy_helpers:=Eval vm_compute in grow_preparation 16(source_callees (function_body guestFn_op_extcodecopy)).
Definition extcopy_member:=member_name extcopy_helpers.
Example extcopy_lexical_scope:
forallb(excluded_entry reader_mark extcopy_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)extcopy_member)(functions guestAst)=true /\excludes_site(fun _=>false)extcopy_member (function_body guestFn_op_extcodecopy)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma extcopy_lexical {F}(en u:state 64 F)q:code en=guest_table ->reached (function_body guestFn_op_extcodecopy) en q u ->reader_mark q=true ->lreach (function_body guestFn_op_extcodecopy) en q u.
Proof. destruct extcopy_lexical_scope as(M & C & B);exact(reached_mark_is_lexical _ _ _ _ _ _ M C B). Qed.
Lemma guard_lexical {F}(en x u:state 64 F)site args:
code en=guest_table ->
reached(function_body guestFn_op_extcodecopy)en copy_after_code x ->
reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
lreach(function_body guestFn_op_extcodecopy)en site u.
Proof.
intros C At Sub Here;apply(extcopy_lexical en u site C).
- eapply reached_trans;[|exact Sub].
eapply reached_child;[exact At|apply seq_left_run].
- destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.
End Qz20bd.

Module Qz20be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz101e Qz3 Qz17c Qz61c Qz1011 Qze1 Qz31e Qz81 Qz5 Qz1010.

Local Abbreviation body:=(function_body guestFn_op_extcodecopy).
Local Definition lookup_name:=strlit "ext_code_of".
Local Definition scratch_key:=strlit "scratch_ptr".
Local Opaque evaluate guest_table.

Local Definition no_lookup (p:prog 64):bool:=
match allcalls lookup_name p with []=>true|_=>false end.

Local Definition before_lookup_names:=Eval vm_compute in grow_preparation 16
(List.map strlit["stack_pop";"to_address_masked";"sat_word";"words_of";"extend_memory_cost1";
"access_gas_cost";"add_sat";"charge_gas";"warm_after_charge";"extend_memory"]).
Local Definition before_lookup_member f:=List.existsb(fun g=>bool_decide(f=g))before_lookup_names.

Local Fixpoint lookup_prefix(p:prog 64):bool:=
match p with
| Seq a b=>no_lookup a &&keeps_key scratch_key before_lookup_member a &&lookup_prefix b
| DecCall _ _ f _ b=>if bool_decide(f=lookup_name) then no_lookup b
else before_lookup_member f &&lookup_prefix b
| _=>false
end.

Local Example lookup_prefix_checked:
forallb(Qz17c.entry_ok scratch_key before_lookup_member)(functions guestAst)=true /\
lookup_prefix body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma no_lookup_reached {F}(en caller:state 64 F)p q args:
no_lookup p=true ->lreach p en q caller ->calls_here q lookup_name args ->False.
Proof.
unfold no_lookup;destruct(allcalls lookup_name p)as[|a rest]eqn:NoneHere;[|discriminate].
intros _ At Here;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Present;now rewrite NoneHere in Present.
Qed.

Local Lemma checked_lookup_entry {F} p:
lookup_prefix p=true ->
forall(en caller:state 64 F)q args,
code en=guest_table ->lreach p en q caller ->calls_here q lookup_name args ->
FLOOKUP(globals caller)scratch_key=FLOOKUP(globals en)scratch_key.
Proof.
induction p;intros Safe en caller q args Code At Here;cbn[lookup_prefix]in Safe;try discriminate Safe.
- apply andb_true_iff in Safe as[Before After];apply andb_true_iff in Before as[No Keep].
destruct(lreach_seq _ _ _ _ _ At)as[(-> & _)|[Left|(mid & Run & Right)]].
+ contradiction.
+ exact(False_rect _(no_lookup_reached en caller p1 q args No Left Here)).
+ assert(MidCode:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code).
rewrite(IHp2 After mid caller q args MidCode Right Here).
exact(run_keeps_key scratch_key before_lookup_member (proj1 lookup_prefix_checked)
(p1,en)Code Keep None mid Run).
- destruct(lreach_deccall _ _ _ _ _ _ _ _ At)
as[(-> & ->)|(b & ls & rt & value & last & Enter & Run & _ & Suffix)];[reflexivity|].
destruct(bool_decide(m0=lookup_name))eqn:IsLookup.
+ exact(False_rect _(no_lookup_reached _ caller p q args Safe Suffix Here)).
+ apply andb_true_iff in Safe as[Allow Rest].
set(next:=set_var _ _ _)in Suffix.
assert(NextCode:code next=guest_table)by
(unfold next;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code).
rewrite(IHp Rest next caller q args NextCode Suffix Here).
exact(run_keeps_key scratch_key before_lookup_member (proj1 lookup_prefix_checked)
(b,set_locals ls(dec_clock en))Code
(allowed_callee _ _ (proj1 lookup_prefix_checked) _ _ _ _ _ _ Code Enter Allow)
_ last Run).
Qed.

Theorem extcopy_lookup_scratch_pointer {F}(en caller:state 64 F)q args:
code en=guest_table ->lreach body en q caller ->calls_here q lookup_name args ->
FLOOKUP(globals caller)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr").
Proof. exact(checked_lookup_entry body(proj2 lookup_prefix_checked)en caller q args). Qed.
End Qz20be.

Module Qz20bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz17d Qz1a8 Qz101e Qz3 Qz17c Qz2b5 Qz4a Qz20be Qz12c7 Qzde Qz17b Qz18 Qz9d Qz2ac Qz61c Qz1011 Qze1 Qz31e Qz81 Qz5 Qz1010 Qz173 Qz17a Qz1bcc.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation xcc:=(function_body guestFn_op_extcodecopy).
Local Definition journal_or_lookup f:=f=strlit "warm_after_charge" \/f=strlit "ext_code_of".
Local Definition protected_copy_key k:=k=strlit "ev" \/k=strlit "frame_mem_ptr".
Local Definition protected_copy_offset i:=i=16 \/i=24 \/i=32 \/i=40 \/i=64.

Local Definition extcopy_writer_names:=Eval vm_compute in
grow_preparation 16 [strlit "warm_after_charge";strlit "ext_code_of"].
Local Definition extcopy_writer_member f:=List.existsb(fun g=>bool_decide(f=g))extcopy_writer_names.

Local Example extcopy_closed_keys k:
protected_copy_key k ->
forallb(Qz17c.entry_ok k extcopy_writer_member)(functions guestAst)=true.
Proof.
intros[->| ->];vm_compute;reflexivity.
Qed.

Local Example extcopy_writer_entry f:
journal_or_lookup f ->extcopy_writer_member f=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Local Example address_mask_decl:
FLOOKUP guest_table(strlit "to_address_masked")=
Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example pop_keeps_ev:preserves_key(strlit "ev")16(strlit "stack_pop")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma extcopy_mask_ev {F}(en caller:state 64 F)ev q args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
lreach xcc en q caller ->calls_here q(strlit "to_address_masked")args ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Ev At Here;cbn[function_body guestFn_op_extcodecopy body]in At.
destruct(lreach_deccall _ _ _ _ _ _ _ _ At)
as[(-> & _)|(body & ls & rt & val & returned & Enter & Run & _ & Route)].
{ cbn[calls_here]in Here;destruct Here as[Impossible _];discriminate Impossible. }
destruct(lreach_deccall _ _ _ _ _ _ _ _ Route)
as[(_ & ->)|(mask_body & mask_locals & mask_shape & mask_value & mask_return & _ & _ & _ & Later)].
- destruct Enter as(vs & _ & Found & _);rewrite Code in Found.
cbn[globals set_var set_locals].
rewrite(preserves_key_sound(strlit "ev")16(strlit "stack_pop")pop_keeps_ev
vs body ls rt Found(set_locals ls(dec_clock en))returned _ Code Run).
exact Ev.
- pose proof(allcalls_reach _ _ _ _ _ _ Later Here)as Impossible.
vm_compute in Impossible;contradiction.
Qed.

Local Example warm_keeps_scratch:
preserves_key(strlit "scratch_ptr")16(strlit "warm_after_charge")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example ext_code_decl:
FLOOKUP guest_table(strlit "ext_code_of")=
Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition extcopy_journal_cells {F}(en:state 64 F)ev:Prop:=
forall q s f args body ls rt v z,lreach xcc en q s ->calls_here q f args ->
journal_or_lookup f ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
forall i,protected_copy_offset i ->memory z(ev+n2w i)%w=memory s(ev+n2w i)%w.

Theorem extcopy_writers_from_returned_cells {F}(en:state 64 F)ev top:
mapped en ->frame_record ev ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord top) ->
extcopy_journal_cells en ev ->xkeep xcc en ev.
Proof.
intros Map Fr Ev Scratch Cells q s f args body ls rt v z At Here Which Enter Run.
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ At))as SiteMap.
pose proof(proj1 SiteMap)as C.
pose proof Enter as(vs & _ & Found & _).
destruct Which as[->|Other].
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ C address_mask_decl Found)as ->.
assert(Room:w2n ev+280<=dimword 64).
{ destruct Fr as(_ & Limit & _);change(w2n ev+280<=2965299200)in Limit;
change(dimword 64)with 18446744073709551616;lia. }
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev v C
(extcopy_mask_ev en s ev q args (proj1 Map) Ev At Here)ltac:(lia)Run)as(Globals & MaskCells).
split.
+ intros i Index;apply MaskCells;left;unfold protected_copy_offset in Index.
rewrite frame_slot_offset by lia;lia.
+ intros k _;now rewrite Globals.
- split.
+ exact(Cells q s f args body ls rt v z At Here Other Enter Run).
+ intros k Key.
destruct Key as[IsEv|[IsFrame| ->]].
* pose proof(extcopy_closed_keys k(or_introl IsEv))as Closed.
exact(run_keeps_key k extcopy_writer_member Closed(body,set_locals ls(dec_clock s))C
(allowed_callee k extcopy_writer_member Closed _ _ _ _ _ _ C Enter(extcopy_writer_entry f Other)) _ z Run).
* pose proof(extcopy_closed_keys k(or_intror IsFrame))as Closed.
exact(run_keeps_key k extcopy_writer_member Closed(body,set_locals ls(dec_clock s))C
(allowed_callee k extcopy_writer_member Closed _ _ _ _ _ _ C Enter(extcopy_writer_entry f Other)) _ z Run).
* destruct Other as[->| ->].
-- rewrite C in Found.
exact(preserves_key_sound(strlit "scratch_ptr")16(strlit "warm_after_charge")warm_keeps_scratch
vs body ls rt Found(set_locals ls(dec_clock s))z _ C Run).
-- pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ext_code_decl Found)as ->.
assert(Top:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top)).
{ rewrite(extcopy_lookup_scratch_pointer en s q args (proj1 Map)At Here);exact Scratch. }
rewrite Top;exact(ext_returns_scratch (set_locals ls(dec_clock s))z top v SiteMap Top Run).
Qed.
End Qz20bf.

Module Qz20c0.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz2064 Qz20b9 Qz1c5c Qz1a9 Qz165f Qz2c Qz130c Qzf28 Qz54 Qz1da Qz1b3.
Local Opaque dispatcher.

Import Qzc Qz10 Qze92 Qz2ee Qzf27 Qz1f02 Qz1cfc.
Import Qz20ba Qz1f04 Qz20bb Qz1f07 Qz127b Qz31e Qz12c1.

Import Qz20bc Qz20bd Qz20bf BBCopy Qz6f5 Qzd7b Qz188a.
Lemma copy_ready_span {F}(s:state 64 F)ev rec:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->copy_ready s ->
forall h,state_frame h=state_frame s ->extcopy_journal_cells h ev ->
forall x,reached(function_body guestFn_op_extcodecopy)h copy_after_code x ->
forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args.
Proof.
intros M Fr Gap St Buf Check h Eq Writers x At site args u Sub Here Placed.
pose proof(proj1 St)as(Ev & _ & _ & base & ht & cap & fp & top & _ & H & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
destruct(executing_scratch_ptr s ev rec St)as(sp & Top & _ & Bound).
rewrite T in Top;injection Top as <-.
destruct Buf as(endptr & Ptr & _ & Len & Fit);rewrite Fp in Ptr;injection Ptr as <-.
pose proof(Check ev Ev)as Ck;unfold copy_range_check in Ck;apply Bool.andb_true_iff in Ck as[Al Gb].
apply N.eqb_eq in Al;apply N.leb_le in Gb.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite Eq;exact M).
assert(G:globals h=globals s)by exact(f_equal (@globals 64 _)Eq).
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _)Eq).
pose proof(extcopy_writers_from_returned_cells h ev top Mh Fr ltac:(rewrite G;exact Ev) ltac:(rewrite G;exact T) Writers)as KW.
refine(copy_logical_span h u site args ev (load_table(memory s)ev 24)(load_table(memory s)ev 32)(load_table(memory s)ev 40)
fp top (load_table(memory s)ev 64)ht Mh Fr _ _ _ _ _ _ Gb Al _ _ Fit Le Len _ KW
(guard_lexical h x u site args(proj1 Mh)At Sub Here) Here Placed).
- rewrite G;exact Ev.
- unfold gas_cell;rewrite Mem;exact H.
- rewrite load_cell_word,Mem;reflexivity.
- rewrite load_cell_word,Mem;reflexivity.
- rewrite load_cell_word,Mem;reflexivity.
- rewrite load_cell_word,Mem;reflexivity.
- rewrite G;exact Fp.
- rewrite G;exact T.
- lia.
Qed.
End Qz20c0.

Module Qz20c1.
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
Import Qz2c8 Qz31e Qz5 Qz3 Qz81 Qze1 Qz318 Qz1adb Qz61c Qz1010 Qz8b1.
Import Qz1adc Qz1f07 Qz1f04 Qze3.

Import Qz1011.
Local Opaque evaluate guest_table guestAst.

Section UniqueCall.
Variable name:funname.
Definition mark_call (p:prog 64):=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=name)
|_=>false end.
Definition absent:=excludes_site mark_call (fun _=>true).
Lemma absent_reach {F} p(s:state 64 F) q u:
lreach p s q u ->absent p=true ->absent q=true.
Proof.
intros R A;induction R;[exact A|].
unfold absent in *;inversion H;subst;cbn[excludes_site]in IHR;
repeat rewrite Bool.andb_true_iff in IHR;try tauto.
destruct(negb _);tauto.
Qed.
Lemma no_call {F} p(s:state 64 F) q u args:
absent p=true ->lreach p s q u ->calls_here q name args ->False.
Proof.
intros A R C;pose proof(absent_reach _ _ _ _ R A)as Q.
destruct q;cbn[calls_here]in C;try contradiction;destruct C as[-> ->];
unfold absent in Q;cbn[excludes_site mark_call]in Q;
assert(Yes:bool_decide(name=name)=true)by(apply bool_decide_spec;reflexivity);rewrite Yes in Q;discriminate.
Qed.

Definition unique_at (p:prog 64):Prop:=forall F (s:state 64 F) q u args q' u' args',
lreach p s q u ->calls_here q name args ->lreach p s q' u' ->calls_here q' name args' ->u=u' /\args=args'.

Lemma unique_plain o args:unique_at(panLang.Call(Some(o,None))name args).
Proof.
intros F s q u a q' u' a' R H R' H'.
destruct(lreach_plain2 _ _ _ _ _ _ R)as(-> & ->);destruct(lreach_plain2 _ _ _ _ _ _ R')as(-> & ->).
destruct H as(_ & ->);destruct H' as(_ & ->);auto.
Qed.
Lemma unique_bind k sh args p:absent p=true ->unique_at(panLang.DecCall k sh name args p).
Proof.
intros A F s q u a q' u' a' R H R' H'.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & ->)|(b & ls & rt & v & z & _ & _ & _ & T)];
[|exfalso;exact(no_call _ _ _ _ _ A T H)].
destruct(lreach_deccall _ _ _ _ _ _ _ _ R')as[(-> & ->)|(b & ls & rt & v & z & _ & _ & _ & T)];
[|exfalso;exact(no_call _ _ _ _ _ A T H')].
destruct H as(_ & ->);destruct H' as(_ & ->);auto.
Qed.
Lemma unique_next k sh f args p:f<>name ->unique_at p ->unique_at(panLang.DecCall k sh f args p).
Proof.
intros Diff IH F s q u a q' u' a' R H R' H'.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & v & z & (vs & A & L & _) & E & _ & T)];
[exfalso;exact(Diff(proj1 H))|].
destruct(lreach_deccall _ _ _ _ _ _ _ _ R')as[(-> & _)|(b' & ls' & rt' & v' & z' & (vs' & A' & L' & _) & E' & _ & T')];
[exfalso;exact(Diff(proj1 H'))|].
rewrite A in A';injection A' as <-;rewrite L in L';injection L' as <- <- <-;rewrite E in E';injection E' as <- <-.
exact(IH _ _ _ _ _ _ _ _ T H T' H').
Qed.
Lemma unique_right p t:absent p=true ->unique_at t ->unique_at(panLang.Seq p t).
Proof.
intros A IH F s q u a q' u' a' R H R' H'.
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[L|(w & E & T)]];[contradiction|exfalso;exact(no_call _ _ _ _ _ A L H)|].
destruct(lreach_seq _ _ _ _ _ R')as[(-> & _)|[L|(w' & E' & T')]];[contradiction|exfalso;exact(no_call _ _ _ _ _ A L H')|].
rewrite E in E';injection E' as <-;exact(IH _ _ _ _ _ _ _ _ T H T' H').
Qed.
Lemma unique_left p t:unique_at p ->absent t=true ->unique_at(panLang.Seq p t).
Proof.
intros IH A F s q u a q' u' a' R H R' H'.
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[L|(w & E & T)]];[contradiction| |exfalso;exact(no_call _ _ _ _ _ A T H)].
destruct(lreach_seq _ _ _ _ _ R')as[(-> & _)|[L'|(w' & E' & T')]];[contradiction| |exfalso;exact(no_call _ _ _ _ _ A T' H')].
exact(IH _ _ _ _ _ _ _ _ L H L' H').
Qed.
End UniqueCall.

Import Qz20bf Qzd4 Qz1f00 Qz1f03 Qz20bd.
Local Abbreviation body60:=(function_body guestFn_op_extcodecopy).
Definition writer60 f:=f=strlit "warm_after_charge" \/f=strlit "ext_code_of".
Lemma one_writer60 f:writer60 f ->unique_at f body60.
Proof.
intros [->| ->];rewrite copy_prefix_shape;unfold copy_prefix,copy_bindings,copy_after_warm,copy_warm,warm_local;
do 10 (apply unique_next;[vm_compute;discriminate|]);apply unique_right;[vm_compute;reflexivity| |vm_compute;reflexivity|].
- apply unique_left;[apply unique_plain|vm_compute;reflexivity].
- do 2 (apply unique_right;[vm_compute;reflexivity|]);apply unique_bind;vm_compute;reflexivity.
Qed.
Lemma writer60_lexical {F} f (h u:state 64 F) q args:
writer60 f ->code h=guest_table ->reached body60 h q u ->calls_here q f args ->lreach body60 h q u.
Proof.
intros Kind C R Here.
refine(reached_mark_is_lexical (mark_call f) extcopy_member _ _ _ _ _ (proj1(proj2 extcopy_lexical_scope)) (proj2(proj2 extcopy_lexical_scope)) C R _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[mark_call];apply bool_decide_spec;reflexivity.
Qed.

Theorem seen_journal_cells {F}(h:state 64 F)ev:
code h=guest_table ->writer_seen body60 h ev(strlit "warm_after_charge") ->writer_seen body60 h ev(strlit "ext_code_of") ->
extcopy_journal_cells h ev.
Proof.
intros C W X q s f args p ls rt rv z Site Here Kind En Run.
assert(Seen:writer_seen body60 h ev f)by(destruct Kind as[->| ->];assumption).
destruct Seen as(q' & s' & args' & p' & ls' & rt' & rv' & z' & R & A & E & Call & Cells).
destruct(one_writer60 f Kind _ h q s args q' s' args' Site Here (writer60_lexical f h s' q' args' Kind C R A) A)as(<- & <-).
destruct En as(vs & V & L & _);destruct E as(vs' & V' & L' & _).
rewrite V in V';injection V' as <-;rewrite L in L';injection L' as <- <- <-;rewrite Run in Call;injection Call as <- <-.
exact Cells.
Qed.
End Qz20c1.

Module Qz20c2.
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

Import Qz12d4 Qz3 Qz1 Qz1c1f Qz2ee Qz1a9 Qz127b Qz473 Qz1c18 Qz1b51 Qz18 Qz1374 Qz2c Qz10 Qz81 Qz54 Qz165f Qz5 Qz1c5c Qzc.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma simple_packet_dispatch {F} main(start a out:state 64 F)root stack ev rec tail l op bs tx msg fence first:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->
rj_inv a ev rec tail l bs tx msg fence first out /\placed_frame_buffer out ev.
Proof.
intros Byte Site Fetch M N Body Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z /\placed_frame_buffer z ev).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (I & B);split;[exact(rj_frame x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(placed_frame_buffer(state_frame y)ev);rewrite SF;exact B. }
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X & C & Obs) & Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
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
End Qz20c2.

Module Qz20c3.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz2064 Qz20b9 Qz1c5c Qz1a9 Qz165f Qz2c Qz130c Qzf28 Qz54 Qz1da Qz1b3.
Local Opaque dispatcher.

Import Qzc Qz10 Qze92 Qz2ee Qzf27 Qz1f02 Qz1cfc.
Import Qz20ba Qz1f04 Qz20bb Qz1f07 Qz127b Qz31e Qz12c1.

Import Qz20c0 Qz20c1 BBCopy.
Import Qz1bf7 Qzfb0 Qze68.
Theorem extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
(exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y) /\
placed_frame_buffer y ev /\(len_aligned h ev ->metered_stack h y ev rec).
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(copy_lookup_reads input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site Time Order Bh Live Floor U V Run Good Ty)
as[(Done & Bt & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & G & Tail & Frame)].
- split;[exists a,b;exact Done|exact(conj Bt K)].
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(copy_tail_reads u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Mu Iu Bu Span Tail Good)as(I & Bt & K).
split.
+ exists aa,ak;exact(bal_inv_frame h last y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak Frame I).
+ split;[exact(buffer_data_transfer last y ev (f_equal (@memory_globals _)Frame)Bt)|].
intro Al;exact(metered_data h last y ev rec (f_equal (@memory_globals _)Frame)(K(G Al))).
Qed.

Theorem extcopy_dispatch_reads input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
refine(simple_dispatch_reads main sys s t 60 ev rec bs pl rows n bo arr tx log builder msg fence first a b
ltac:(cbn;auto 8) At Fetch Ms Fr Lo Gap (conj(conj St Ix)(conj St L)) _ Call).
intros h y r Site Eq ((_ & Ih) & LF) Run Good.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
destruct(extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Run Good)as(Post & _).
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[exact(conj(proj1 Ly)Iy)|exists aa,ak;exact Ly].
Qed.

Import Qz20c2.
Theorem extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev) /\
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(extcopy_dispatch_reads input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(simple_packet_dispatch main sys s t root stack ev rec tail l 60 bs tx msg fence first ltac:(cbn;auto 8) At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & _ & LF & Ih).
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
destruct(extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Run Good)as((_ & _ & _ & Jy & _) & By & _).
exact(conj Jy By).
Qed.
End Qz20c3.

Module Qz20c4.
Import Qz1.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1b4.
Import Qzde Qz4f Qz1b11 Qz127b Qz63 Qz5f7 Qz5d5 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe BBCopy Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Definition read_memory_code {F}(s:state 64 F)(v:N):Prop:=
v=32 \/((v=55 \/v=57 \/v=62 \/v=94) /\copy_ready s) \/v=81 \/(exists rev,v=output_byte rev) \/((v=82 \/v=83) /\forall ev,active_child s ev ->store_range_check(memory s)ev=true).
Lemma memory_read_interval input ctxt s0 k (s t:state 64 HostMemory.HostMemory) v ev rec hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call s ->read_memory_code s v ->
Qz1be3.keccak_ready s ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall key,List.In key table_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call.
pose proof(proj1 X)as St;pose proof St as(E & R & _ & Bank).
assert(Weaken:(startup_stack t ev rec /\(forall key,List.In key table_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
startup_stack t ev rec /\(forall key,List.In key table_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros(S & K & Keep);split;[exact S|split;[exact K|]];intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Kind as[->|Kind].
- destruct(keccak_low_dispatch input ctxt s0 k s t ev rec hp Decl Site Fetch M Fr Lo Gap X Buf A Ptr Kready Call)as(S & K & Keep).
split;[exact S|split;[exact K|]];intros;apply Keep;lia.
- destruct Kind as[(Copy & Ready)|Kind].
+ destruct(copy_cells s ev Buf A(Ready ev E))as(Lc & Gc & GM & Al & Roof).
destruct Copy as[->|[->|[->| ->]]].
* apply Weaken;exact(copy_low_dispatch input ctxt s0 k s t true ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
* apply Weaken;exact(copy_low_dispatch input ctxt s0 k s t false ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
* apply Weaken;exact(rdc_low_dispatch input ctxt s0 k s t ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
* destruct(mcopy_low_dispatch input ctxt s0 k s t ev rec hp _ _ Decl Site Fetch M Fr Lo Gap X Buf A Ptr Lc Gc GM Al Roof Call)as(S & K & Keep).
exact(conj S(conj K(fun addr _=>Keep addr))).
+ apply Weaken;destruct Kind as[->|[(rev & ->)|(Store & Check)]].
* exact(mload_low_dispatch s t ev rec Fetch M Fr Lo Gap St Buf A Call).
* exact(output_low_dispatch input ctxt s0 k s t rev ev rec Decl Site Fetch M Fr Lo Gap X Buf A Call).
* destruct(checked_store_fields s ev rec Fr St Buf(Check ev E))as(cur & gas & Lc & Gc & GM & Al & Roof).
destruct Store as[->| ->].
-- exact(wide_store_low_dispatch s t ev rec cur gas Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
-- exact(byte_store_low_dispatch s t ev rec cur gas Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
Qed.

Lemma memory_read_head input ctxt s0 k (s t:state 64 HostMemory.HostMemory) v ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call s ->read_memory_code s v ->
w2n sponge_frontier<=w2n bs ->Qz1be3.keccak_ready s ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->
read_head bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Decl Site Kind Sponge Kready M A X Buf Fetch (Ix & child & r & a & b & Fr & Lo & Gap & St & L) Call.
pose proof(proj1 X)as(E & R & _ & Bank);pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Ptr & Align & Lim & _).
pose proof(memory_read_interval input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)
as(Stack & Keys & Interval).
assert(Low:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros addr Start Stop;apply Interval;lia).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Ptr).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;auto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;auto).
pose proof(lookup_handles_interval s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix Ptr Ht Align
(conj(N.le_refl _)Lim) BG TG Dom Byte Low)as IxT.
split;[exact IxT|].
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap(conj Stack _)))).
destruct L as(G & (floor & Rows) & Links).
split;[exact(proj1(proj1 IxT))|].
assert(Slots:(forall off,off=168 \/off=176 ->gas_cell t ev off=gas_cell s ev off) ->
(exists h,Qzef6.child_access_rows t h ev a b) /\Qzf0c.child_message_links t ev msg).
{ intro Keep;destruct(interval_child_rows s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Ptr Rows Links Dom Byte
Low Keep)as(Rt & Lt);split;[exists hp;exact Rt|exact Lt]. }
apply Slots.
intros off O.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top;change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n(ev+n2w off)%w=w2n ev+off)by(apply frame_slot_offset;lia).
assert(D:forall i,i<=232 ->i<>off ->(ev+n2w off)%w<>(ev+n2w i)%w).
{ intros i B N Eq;apply(f_equal w2n)in Eq;rewrite H,frame_slot_offset in Eq by lia;lia. }
assert(Cls:kept_class ev rec (ev+n2w off)%w).
{ split;[right;lia|intros i I;apply D;cbn in I;intuition lia]. }
assert(Out:handler_outside ev rec (ev+n2w off)%w).
{ split;[intros i I;apply D;cbn in I;intuition lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite H,frame_slot_offset in Eq by lia;lia. }
assert(Cp:cellP s ev rec (ev+n2w off)%w (memory s (ev+n2w off)%w)).
{ split;[exact X|split;[|reflexivity]].
destruct Bank as(base & sp & cap & fp & top & B & _ & C & _ & _ & _ & End & _).
intros base' cap' B' C';rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;right;lia.
}
pose proof(D 32 ltac:(lia) ltac:(lia))as N32;pose proof(D 40 ltac:(lia) ltac:(lia))as N40.
unfold gas_cell;destruct Kind as[->|Kind].
- exact(keccak_dispatch_cell input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out ltac:(lia) N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy & Ready)|Kind].
+ destruct(copy_cells s ev Buf A(Ready ev E))as(Lc & Gc & GM & Al & Roof).
destruct Copy as[->|[->|[->| ->]]].
* exact(copy_dispatch_cell input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia) N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(copy_dispatch_cell input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia) N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(rdc_dispatch_cell input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia) N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
* exact(mcopy_dispatch_cell input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out ltac:(lia) N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+ destruct Kind as[->|[(rev & ->)|(Store & Check)]].
* exact(mload_dispatch_cell s t ev rec _ Fetch M Fr Gap Cls Out ltac:(lia) N32 N40 Buf A Cp Call).
* assert(Away:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 (ev+n2w off)%w).
{ intros i I;unfold outside_interval;cbn in I;intuition lia. }
exact(output_dispatch_cell input ctxt s0 k s t rev ev rec _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia) N32 N40 Away Buf A Cp Call).
* destruct(checked_store_fields s ev rec Fr St Buf(Check ev E))as(cur & gas & Lc & Gc & GM & Al & Roof).
destruct Store as[->| ->].
-- exact(wide_store_dispatch_cell s t ev rec _ cur gas Fetch M Fr Gap Cls Out ltac:(lia) N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(byte_store_dispatch_cell s t ev rec _ cur gas Fetch M Fr Gap Cls Out ltac:(lia) N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.

Import Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af.

Definition read_writer {F}(s:state 64 F) v:Prop:=
List.In v packet_writers \/List.In v packet_ranges /\packet_range_failure s v.
Lemma memory_partition {F}(s:state 64 F) v:
~read_memory_code s v ->read_case v ->read_writer s v.
Proof.
intros No [W|[Range|[IsMload|[Hash|[Ret|Rev]]]]];[now left| | | | |].
- right;split;[exact Range|].
destruct(classic(packet_range_failure s v))as[Failed|Safe];[exact Failed|].
exfalso;apply No;right.
assert(Split:(v=55 \/v=57 \/v=62 \/v=94) \/v=82 \/v=83)by(cbn in Range;intuition congruence).
destruct Split as[Copy|Store].
+ left;split;[exact Copy|];intros ev Active.
unfold copy_range_check;apply andb_true_iff;split.
* apply N.eqb_eq;apply NNPP;intro Bad;apply Safe;exists ev;split;[exact Active|now left].
* apply N.leb_le;apply N.nlt_ge;intro Bad;apply Safe;exists ev;split;[exact Active|].
right;right;split;[cbn;intuition congruence|exact Bad].
+ right;right;right;split;[exact Store|];intros ev Active.
unfold store_range_check;apply andb_true_iff;split.
* apply N.eqb_eq;apply NNPP;intro Bad;apply Safe;exists ev;split;[exact Active|now left].
* apply N.ltb_lt;apply N.nle_gt;intro Bad;apply Safe;exists ev;split;[exact Active|].
right;left;split;[cbn;intuition congruence|exact Bad].
- exfalso;apply No;right;right;now left.
- exfalso;apply No;now left.
- exfalso;apply No;right;right;right;left;exists false;exact Ret.
- exfalso;apply No;right;right;right;left;exists true;exact Rev.
Qed.

Import Qz3 Qz20c0 Qz20c3 Qz20ba Qz12bc Qz1aac Qz4f Qz3d1 Qz1c1f Qz1b51.
Definition selfbalance_ready (s:state 64 HostMemory.HostMemory) bs tx:Prop:=
forall ev,active_child s ev ->exists cm target,
w2n cm+40<=scratchStart /\gas_cell s ev 112=Word cm /\gas_cell s cm 32=Word target /\
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall h en,state_frame h=state_frame s ->
reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en ->lookup_key en bs tx target).

Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition read_after_memory (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->read_origin head a b ->RH a ->~read_memory_code a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->(w2n op=60 ->~copy_ready a) ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->read_writer a(w2n op) ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->read_writer a(w2n op) ->W b)).



End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition memory_steps lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->
packet_writer_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
read_after_memory bs pl rows n bo arr tx log builder msg fence first head cut.

Theorem memory_steps_sound lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->w2n sponge_frontier<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
memory_steps lower ->coupled_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Eq Sponge M Base Root U P Sys Path SysTime Steps cut Le Before.
destruct(Steps cut Le Before)as(Writers & Finish & Dispatch).
split;[exact Writers|split;[exact Finish|]].
intros a b op At Fetch Run Time Origin Live.
destruct(classic(read_memory_code a(w2n op)))as[H|No].
2:{ destruct(classic((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 /\copy_ready a \/w2n op=71 /\selfbalance_ready a bs tx))as[Account|Other].
{ destruct Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
destruct Live as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Site:reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call a)by(rewrite <-Eq;exact(reached_trans _ _ _ _ _ _ Root At)).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx Decl Site Bs Ts BT ltac:(lia))as Order.
assert(Sy:reached Qz1e.entry_call (set_clock k s0) (function_body guestFn_process_unchecked_system_transaction)sys)by(now rewrite <-Eq).
unfold w2w in Fetch;destruct Account as[Code|[(Code & Span)|(Code & Ready)]].
{ destruct(account_dispatch_reads input ctxt s0 k sys a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
Decl Code Sy (reached_trans _ _ _ _ _ _ Path At) ltac:(rewrite <-Eq;exact U) ltac:(rewrite <-Eq;exact P) SysTime Sponge Order N
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run)as(I & W).
split;intros;assumption. }
{ rewrite Code in Fetch.
assert(Buf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buffer).
destruct(extcopy_dispatch_reads input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
Decl Span Buf Sy (reached_trans _ _ _ _ _ _ Path At) ltac:(rewrite <-Eq;exact U) ltac:(rewrite <-Eq;exact P) SysTime Sponge Order N
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run)as(I & W).
split;intros;assumption. }
rewrite Code in Fetch;destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
destruct(selfbalance_dispatch_reads input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
Decl Sy (reached_trans _ _ _ _ _ _ Path At) ltac:(rewrite <-Eq;exact U) ltac:(rewrite <-Eq;exact P) SysTime Sponge Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run)as(I & W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Time Origin Live No (fun code=>Other(or_introl(or_introl code))) (fun code=>Other(or_introl(or_intror(or_introl code)))) (fun code=>Other(or_introl(or_intror(or_intror code)))) (fun code span=>Other(or_intror(or_introl(conj code span)))) (fun code ready=>Other(or_intror(or_intror(conj code ready)))))as(I & W).
split;[intros Ar B T N Pr C;exact(I Ar B T N Pr(memory_partition _ _ No C))|
intros Ix Ar B T N Pr C;exact(W Ix Ar B T N Pr(memory_partition _ _ No C))]. }
destruct Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(Before pre Prefix On ltac:(lia))as(_ & (ev & rec & tail & root & stack & X & _ & _ & _ & _ & Buf & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:state_frame a=state_frame pre)by exact Frame.
assert(A:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Fr).
assert(E:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Fr).
assert(B:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Fr).
unfold w2w in Fetch.
assert(Site:reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call a)by(rewrite <-Eq;exact(reached_trans _ _ _ _ _ _ Root At)).
destruct(memory_read_head input ctxt s0 k a b (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
Decl Site H Sponge (keccak_ready_at_dispatch start a M Base (reached_trans _ _ _ _ _ _ Root At)) (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) A E B Fetch Live Run)as(I & W).
split;intros;assumption.
Qed.
End JointSteps.
End Qz20c4.

Module Qz20c5.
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
Import Qz1c5b Qz1bf1 Qz1bf8 Qz1bf7 Qz1bf4 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qze05 Qz44f Qzfb0 Qz4a Qz23 Qz1305 Qz12bc Qz473 Qz1b51 Qz1300 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1cf9 Qz1e Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Theorem selfbalance_metered input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_op_selfbalance)h ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
len_aligned h ev ->metered_stack h t ev rec.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Live0:aligned_stack h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(metered_phrase balance_fee h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee);destruct o;exact Good || contradiction. }
pose proof(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(metered_phrase balance_fee h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(indexed_stack_phrase_flow balance_fee h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:gas_cell mid ev 112=Word cm).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid cm 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached(function_body guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz81.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(indexed_stack_transfer mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(rj_frame mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Key:lookup_key en bs tx target).
{ destruct TK as[Lo|[(Hi & Fit)|Gen]].
- exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp & Kb).
assert(Ka:has_word en(strlit "addr")target)by(unfold has_word,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root GetAt) U P Body ltac:(lia) N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold gas_cell.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply frame_slot_offset;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
exact(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root GetAt)(proj1(proj1(proj2 ISe)))target Kp Ka Spen
ltac:(rewrite O;lia)ltac:(rewrite O;lia) U P Body ltac:(lia)). }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as <- <-.
refine(metered_data h fin _ ev rec eq_refl _).
pose proof(metered_data h z last ev rec eq_refl Z)as Last.
apply(metered_chain h last fin ev rec Last).
apply(metered_phrase balance_tail last fin ev rec 3 o selfbalance_tail_checked (mapped_preserved _ _ _ _ Body Mm) Fr Gap (proj1 Last) Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz20c5.

Module Qz20c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Import Qz1305.
Import Qz23 Qz1e Qz165f Qz1300 Qz130c Qz1af Qze05 Qz48f Qz1bf0 Qz3d2.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Import Qz44f Qz5d5 Qz330 Qz63 Qz1bf1.
Import Qze69 Qz1592.
Definition selfbalance_name:=strlit "op_selfbalance".
Example balance_route:exists cost,dispatch_route(n2w 71)dispatcher=Some(cost,Some(nullary_leaf selfbalance_name)).
Proof. vm_compute;eexists;reflexivity. Qed.
Example balance_lookup:lookup_code guest_table selfbalance_name (@nil(panSem.v 64))=Some(function_body guestFn_op_selfbalance,(FEMPTY,One)).
Proof.
unfold lookup_code;assert(Fn:FLOOKUP guest_table selfbalance_name=Some([],(function_body guestFn_op_selfbalance,One)))by(vm_compute;reflexivity);rewrite Fn.
match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity.
Qed.
End Qz20c6.

Module Qz20c7.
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
Import Qz1af8 Qz20c4 Qz1bf7 Qz20a6 Qz20c5 Qz8b7 Qz1afc Qz3 Qz1c1f Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1305 Qz20c6 Qz12bc Qz473 Qz1582 Qz1b51 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz5d5 Qz10 Qz476 Qz81 Qz165f Qze3 Qz5 Qz1cf9 Qz1e Qzc Qz3c3 Qz1595 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Lemma local_nullary_body {F} root (start s t:state 64 F) (op:word 64) f body:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
reached root start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
reached root start body(set_locals FEMPTY(dec_clock(dispatch_entry s op))).
Proof.
intros (cost & R) Fn Root Fetch M Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
reached root start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:Qz81.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached root start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & _)|(exn & h & Run & _)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.

Theorem self_dispatch_metered input ctxt s0 k s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
nested_frames root stack((ev,rec)::tail) ->selfbalance_ready s bs tx ->
rj_inv s ev rec tail l bs tx msg fence first s ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->len_aligned s ev ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start M Root N Ready Live IS Sponge U P Fetch Run Low Al.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Fn:FLOOKUP guest_table selfbalance_name=Some([],(function_body guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Qz20c6.balance_route Fn (reached_root _ _) Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 71))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
destruct(Ready ev(proj1(proj1 IS)))as(cm & target & Lim & Ptr & Tgt & Key).
assert(K:w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en ->lookup_key en bs tx target).
{ destruct Key as[A|[A|A]];[now left|right;now left|right;right;intros en;exact(A h en eq_refl)]. }
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 71))=(r,z) ->finish_or_error r ->
bank_words s z ev rec /\metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 71)) z _ _ _
(fun x=>bank_words s x ev rec /\metered_stack s x ev rec) r Qz20c6.balance_route
Qz20c6.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq (B & C);exact(conj(bank_words_data s x y ev rec Eq B)(metered_data s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh & Ch & _).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
destruct(selfbalance_rj2 input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target
D Site N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time)as(X & _ & Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(selfbalance_metered input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target
D Site N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al). }
split;[exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End Qz20c7.

Module Qz20c8.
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
Import Qz1af8 Qz1bf7 Qz1bf4 Qz20a6 Qz20c7 Qz1eea Qz1ee9 Qz1d26 Qz1899 Qz1d25 Qz1d14 Qz1d24 Qz1c28 Qz1c15 Qz3 Qz17c Qzed Qz138d Qz189e Qz138b Qz1529 Qz1527 Qzfb0 Qz1a9 Qzde Qz152c Qz1aac Qz138f Qz473 Qz1582 Qzf21 Qz18 Qzdf7 Qz2c Qz2ac Qze1 Qz8c7 Qz81 Qze3 Qz138e Qz5 Qz1e Qz3c3 Qz8f2 Qz1595 Qz6ac.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Example sload_route:exists cost,dispatch_route(n2w 84)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_sload"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Theorem sload_dispatch_metered {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb a b:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
let h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 84)))in
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run.
assert(Fn:FLOOKUP guest_table(strlit "op_sload")=Some([],(function_body guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 84))=(r,z) ->finish_or_error r ->
bank_words s z ev rec /\metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 84)) z _ _ _
(fun x=>bank_words s x ev rec /\metered_stack s x ev rec) r sload_route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq (B & C);exact(conj(bank_words_data s x y ev rec Eq B)(metered_data s x y ev rec Eq C)).
- intros y o Body Flow.
exact(sload_metered h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
Ms Ready (proj1(proj1(proj1 Live))) Fr Gap Kb Lo Hi All Order Frames Live Body Flow). }
split;[exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.

Import Qz5d5 Qz8b8 Qz12c5.

Import Qz1c13 Qz1c12 Qz1f08 Qz1c14 Qz11c8 Qz54 Qz1010 Qz31e.
Import Qz1c09 Qz670.
Definition sload_head_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first :=
forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
exists ws item,witness_cache_after_workspaces start ws /\
(forall b len,cache_regions ws item b len ->segment_apart b len bs 80) /\
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma get_from_cache_head {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sload_head_cache start (state_frame h) bs pl rows n bo arr tx log builder msg fence first ->
sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order Head site x args ls rt L Here En.
destruct(Head kb Kb)as(ws & item & Work & _ & Start).
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder msg fence first Start Lo Hi Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
destruct(Qz1c14.sload_calls_cached h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))
Kb Lo Hi Sk Order Ready x site (strlit "get_storage") args L Here (or_intror eq_refl))as((_ & _ & (_ & Skx) & _) & Out).
split;[exact Skx|exists ws,item;split;[exact Work|]].
pose proof(proj1(proj2 Input))as Apart.
split;[exact Apart|].
exact(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl)).
Qed.

Theorem initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "op_sload")=Some([],(function_body guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 84)))).
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready (proj1(proj1(proj1 Live))) Fr Key ltac:(change sourceBase with 2701131776 in Low;lia) Hi (proj2(All _ _ Path)) Order Head)as Entry.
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
refine(sload_dispatch_metered s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b
Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run).
intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))).
Qed.
End Qz20c8.

Module Qz20c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz1c09 Qz20c8 Qz1321 Qzdf7 Qz1390 Qz11c8 Qz54 Qze99 Qze97 Qz5 Qz670 Qzc0d.
Import Qz3 Qz10d5 Qz1ef9 Qz44f Qz1e Qz81.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import alignment.



(* Only initialization uses the block record as an upper bound on the arrays.
   The runtime invariant stores disjointness instead, allowing relocation. *)
Theorem sload_cache_seed {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->
witness_cache_after_workspaces start ws ->
(forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys (hp & old & fresh & warm & Layout) kb At.
specialize(Keys kb At).
pose proof Layout as(H & A & Cap & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
assert(Span:forall b len,cache_regions ws item b len ->w2n ws<=w2n b /\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> & _)|S];[lia|].
pose proof Cache as(_ & _ & _ & Gap & Ready).
pose proof(instance_segment_after_header s bs item Ready b len S);lia.
- exact(proj2(proj2(cache_regions_fit s bs ws item Low Cache b len Seg))). }
exists ws,item;split;[exact Work|].
split;[intros b len S;left;exact(proj2(Span b len S))|].
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(cache_regions_frame s (state_frame s) bs hp ws item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- split.
+ intros b len S;destruct(Span b len S);pose proof(block_key_above_record bs ltac:(lia));left;lia.
+ split.
* intros b len S;destruct(Span b len S);right;lia.
* exists hp,old,fresh,warm;split.
{ exact(runtime_lookup_layout_frame s (state_frame s) bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A (conj(N.le_refl _)Cap) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base & Width & Stride & Rep) & Away).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride c k T)as(B & Min & End).
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.

Theorem system_sload_cache_seed input ctxt s0 k sys p s bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p s ->
witness_storage_cache s bs ws item ->witness_cache_after_workspaces start ws ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Path Cache Work Run.
refine(sload_cache_seed start s bs pl rows n bo arr tx log builder msg fence first ws item Cache _ Work _ Run).
- eapply N.le_trans;[|exact(proj1 Work)];vm_compute;discriminate.
- intros kb At.
pose proof(system_key_before_world input ctxt s0 k sys p s kb ws D Sys Path At (proj1 Cache));lia.
Qed.
End Qz20c9.

Module Qz20ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1597 Qz1bf7 Qz1bf4 Qz1cfd Qz1bf6 Qz20a6 Qzd4 Qz1893 Qz189e Qz188a Qzfb0 Qz1a9 Qz4a Qzde Qz1fc4 Qz8b1 Qz15aa Qz473 Qz18 Qz2c Qz15ab Qz15af Qz55 Qz6f5 Qz5 Qz1fc5 Qz15ac Qz3b9 Qz3c3 Qz157d.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Lemma short_bank_before_catch {F}(s z:state 64 F) ev rec (b:word 8) r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
cell_nat s ev 16<opcode_pop_prefix(w2w b) ->
evaluate(dispatcher,dispatch_entry s(w2w b))=(r,z) ->finish_or_error r ->bank_words s z ev rec.
Proof.
intros M Fr Gap (St & Bank & Record) Short Step Flow;set(en:=dispatch_entry s(w2w b))in *.
set(P:=fun x:state 64 F=>(swap_catalog_state s x ev rec /\observed_equal s x ev rec) /\bank_excludes_record x ev rec).
assert(Data:forall x y,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq ((Live & Watch) & B);split;[split;[exact(swap_catalog_data s x y ev rec Eq Live)|]|exact(bank_exclusion_data x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(short_operand_dispatch ev rec P (fun x H=>proj1(proj1(proj1 H))) Data _ en z (w2w b) r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last (Live & B) Entry Call Good;split.
- exact(operand_fault_observations s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(operand_binding_bank x ev rec f args cost p ls rt o last Price Mx Fx (proj1(proj1(proj1 Live))) Entry Call Good B). }
destruct Body as(((Live & _) & Watch) & B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e & c & E & C & Fe & Low & G & Old).
unfold active_child in E;rewrite(proj1 St)in E;injection E as <-;rewrite(proj1(proj2 St))in C;injection C as <-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->gas_cell z rec i=gas_cell s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold load_table;change(theWord(memory z (rec+n2w 48)%w))with(theWord(gas_cell z rec 48));
change(theWord(memory z (rec+n2w 56)%w))with(theWord(gas_cell z rec 56));rewrite !W by lia;exact Old.
Qed.

Lemma short_metered_dispatch {F}(s t:state 64 F) ev rec (op:word 8):
(early_dispatch_exit s op \/short_stack_at s op) ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros Case Fetch M Fr Gap (Stack & L) Call.
pose proof(proj1 Stack)as St.
split.
{ destruct Case as[E|(e & Active & Short)].
- exact(early_bank s t ev rec op E Fetch M Fr Gap Stack Call).
- unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
exact(short_operand_dispatch_bank s t ev rec op M Fr Gap Stack Short Fetch Call). }
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(w2w op))=(r,z) ->finish_or_error r ->metered_stack s z ev rec).
{ intros z r Step Flow.
assert(Sz:executing_stack_state z ev rec).
{ destruct Case as[E|(e & Active & Short)].
- exact(executing_stack_data s z ev rec (f_equal (@memory_globals _) (early_unchanged s z op r E M Step Flow)) Stack).
- unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
exact(proj1(short_bank_before_catch s z ev rec op r M Fr Gap Stack Short Step Flow)). }
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>swap_catalog_state s x ev rec /\globals x=globals s /\
forall a,operand_untouched ev a ->memory x a=memory s a).
assert(Act:Q z).
{ pose proof Step as Run;pose proof Flow as Good.
destruct Case as[Early|(e & Active & Short)].
{ pose proof(early_unchanged s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal (@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal (@memory 64 F)Eq).
split;[apply(swap_catalog_data s s z ev rec (f_equal (@memory_globals F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
refine(short_operand_dispatch ev rec Q (fun x H=>proj1(proj1 H)) _ _ en z (w2w op) r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl))) Run Good).
- intros x y E (C & G & W);split;[exact(swap_catalog_data s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & G & W) Entry Body End;split.
+ exact(operand_catalog_invocation s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ destruct(operand_words x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K & Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct Act as(_ & _ & W).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall i,32<=i<=192 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I;apply W;split.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(len_aligned_keep s z ev L (Keep 32 ltac:(lia))))|].
rewrite(spendable_fields s z ev (Keep 64 ltac:(lia))(Keep 192 ltac:(lia)));lia. }
destruct(metered_dispatch s t ev rec _ Fetch M Fr Gap Action Call)as((_ & Al) & Pay);exact(conj Al Pay).
Qed.
End Qz20ca.

Module Qz20cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz2097 Qz2092 Qz20a1 Qz208f Qz20a6 Qz20ca Qz1f4d Qz1893 Qz188a Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz10 Qz15af Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz15ac Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Definition funded_pending {F}(s t:state 64 F) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
(List.In(w2n b)packet_writers)).

Lemma short_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(early_dispatch_exit(dec_clock s)b \/short_stack_at(dec_clock s)b) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
destruct(short_metered_dispatch en u ev rec b Rule Fetch Ms Fr Gap (conj Live Aligned) Call)as((Next & Keep) & Len & Pay).
destruct(proj1(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
assert(Obs:observed_equal s t ev rec).
{ intros a A;rewrite(f_equal (@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(len_aligned_keep u t ev Len);now rewrite(f_equal (@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) _ (proj1 Meter)).
change(spendable(state_frame t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.

Definition writer_meter_steps {F}(start head:state 64 F) cut:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.


Theorem writer_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
writer_meter_steps start head cut ->local_meter_steps start head cut.
Proof.
intros D start M Root Block Steps.
apply(reader_meter_sound input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(cleanup_step(dec_clock x)y j))as[Done|NC];[exact(Other(or_introl Done))|].
destruct Pending as[Done|(pc & b & Pc & Fetch & Byte)];[contradiction|].
destruct(classical_dec(early_dispatch_exit(dec_clock x)b \/short_stack_at(dec_clock x)b))as[Short|Long].
- pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
exact(short_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch Short).
- apply Other;right;split;[exact NC|];exists pc,b;split;[exact Pc|split;[exact Fetch|]].
exact(conj(fun E=>Long(or_introl E))(conj(fun S=>Long(or_intror S))Byte)).
Qed.
End Qz20cb.

Module Qz20cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz127b.
Lemma writer_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached Qz1e.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
bank_words en u ev rec /\len_aligned u ev /\spendable u ev<=spendable en ev) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
pose proof(reached_iteration_dispatch _ _ (dec_clock s)t j pc (proj1 Ms)(reached_root _ _) Run Work NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest (conj E(conj R Spill)) Live Aligned Fetch Call)as((Next & Keep) & Len & Pay).
destruct(proj1(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
assert(Obs:observed_equal s t ev rec).
{ intros a A;rewrite(f_equal (@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(len_aligned_keep u t ev Len);now rewrite(f_equal (@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) _ (proj1 Meter)).
change(spendable(state_frame t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.


Definition self_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
funded_pending s t j /\
(~cleanup_step s t j ->forall pc,eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(n2w 71)) ->
~selfbalance_ready s bs tx).

Definition self_meter_steps (start head:state 64 HostMemory.HostMemory) cut bs tx:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
self_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem self_meter_sound input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
self_meter_steps start head cut bs tx ->writer_meter_steps start head cut.
Proof.
intros D start M Root Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(cleanup_step(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- destruct(classical_dec(self_pending(dec_clock x)y j bs tx))as[Rest|Hit];[exact(Other Rest)|].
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
destruct(Earlier x Prefix On ltac:(lia))as(((Full & C) & _) & _ & Ix & _).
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
End Qz20cc.

Module Qz20cd.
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
Import Qz1c5b Qz1280 Qz1cfc Qz8b7 Qz3 Qz1 Qz1c1f Qz1d00 Qz1d01 Qz44f Qz23 Qz12bc Qz1b51 Qz127e Qz18 Qz186f Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qze3 Qz12c2 Qze97 Qz5 Qz1cf9 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem ext_high_meter input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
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
pose proof(rj_frame ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_high_k input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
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
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n heap_limit)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal (@memory 64 _) Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal (@memory 64 _) Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End Qz20cd.

Module Qz20ce.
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
Import Qz1c5b Qze6b Qz1cfc Qz1efe Qz1bf8 Qz1bf7 Qz1d03 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qz1c1f Qze05 Qz44f Qzfb0 Qz4a Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qz2c Qze6a Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.


Import Qz1eff Qz20cd Qz1d05 Qz127e Qz1280 Qz8f2 Qzdf7.

Example size_meter_checks:checked_effects(effect_function metered_call 3)size_tail=true /\
checked_effects(effect_function metered_call 2)size_charge=true.
Proof. vm_compute;split;reflexivity. Qed.

Example account_tail_meter_checks:checked_effects(effect_function metered_call 3)bal_tail=true /\
checked_effects(effect_function metered_call 3)Qz1cfc.hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem lookup_tail_metered (ext:bool) input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function metered_call 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
checked_effects(effect_function metered_call 2)chg=true ->(ext=true ->storage_key_order bs tx) ->
reached Qz1e.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
len_aligned h ev ->metered_stack h t ev rec.
Proof.
intros D start Shape Ct Cc Ka Kc Fee Order Root Bh Sponge U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:metered_stack h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(metered_fields h h t ev rec Mh (proj1(proj1(proj1(proj2 Done)))) K). }
apply(metered_data h l1 t ev rec (f_equal (@memory_globals _) F1)).
pose proof(metered_fields h h u1 ev rec Mh (proj1(proj1(proj1(proj2 B1)))) K1)as G1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(metered_data h l2 l1 ev rec (f_equal (@memory_globals _) F2)).
pose proof(metered_fields h u1 u2 ev rec G1 (proj1(proj1(proj1(proj2 B2)))) K2)as G2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(metered_fields h u2 l2 ev rec G2 (proj1(proj1(proj1(proj2 Done)))) K). }
apply(metered_data h l3 l2 ev rec (f_equal (@memory_globals _) F3)).
pose proof(metered_fields h u2 u3 ev rec G2 (proj1(proj1(proj1(proj2 B3)))) K3)as G3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(metered_chain h u3 l3 ev rec G3 (metered_phrase chg u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1 G3) E Lf)). }
pose proof(metered_chain h u3 u4 ev rec G3 (metered_phrase chg u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1 G3) E Logic.I))as G4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(bal_warm_above u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:metered_stack h u5 ev rec).
{ apply(metered_fields h u4 u5 ev rec G4 (proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(bal_warm_cache u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(block_key_address bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(metered_data h last l3 ev rec (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
exact(ext_high_meter input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body _ ltac:(rewrite Slot by exact I;lia)). }
pose proof(metered_data h z u6 ev rec eq_refl Z)as G6.
exact(metered_chain h u6 last ev rec G6 (metered_phrase T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
- destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(metered_data h last l3 ev rec (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
exact(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia) ltac:(rewrite Slot by exact I;lia) U P Body ltac:(lia)). }
pose proof(metered_data h z u6 ev rec eq_refl Z)as G6.
exact(metered_chain h u6 last ev rec G6 (metered_phrase T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End Qz20ce.

Module Qz20cf.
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
Import Qz1af8 Qz1cfc Qz20ce Qz1bf7 Qz20a6 Qz20c7 Qz8b7 Qz3 Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz473 Qz1582 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz3c3 Qz1595.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import Qz1d05 Qz1aac.

Import Qz20c3 BBCopy Qz127b Qz12c1 Qz1da.
Inductive account_operation:=ReadHash|ReadBalance|ReadSize|ReadCopy.
Definition account_opcode (op:account_operation):word 64:=
n2w(match op with ReadHash=>63|ReadBalance=>49|ReadSize=>59|ReadCopy=>60 end).
Definition account_handler (op:account_operation):=
match op with ReadHash=>guestFn_op_extcodehash|ReadBalance=>guestFn_op_balance|ReadSize=>guestFn_op_extcodesize|ReadCopy=>guestFn_op_extcodecopy end.
Definition account_name (op:account_operation):=
strlit(match op with ReadHash=>"op_extcodehash"|ReadBalance=>"op_balance"|ReadSize=>"op_extcodesize"|ReadCopy=>"op_extcodecopy" end).

Theorem account_dispatch_metered (op:account_operation) input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->copy_ready s ->placed_frame_buffer s ev ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
eval s frame_opcode_fetch=Some(ValWord(account_opcode op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->len_aligned s ev ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys RunAt GlobalTime Ready Buf Live Sponge U P Fetch Run Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys RunAt)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Live)as N.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Route:exists cost,dispatch_route (account_opcode op) dispatcher=Some(cost,Some(nullary_leaf(account_name op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(account_name op)=Some([],(function_body(account_handler op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Route Fn (reached_root _ _) Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(account_opcode op))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(account_opcode op))=(r,z) ->finish_or_error r ->
bank_words s z ev rec /\metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(account_opcode op)) z _ _ _
(fun x=>bank_words s x ev rec /\metered_stack s x ev rec) r Route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq (B & C);exact(conj(bank_words_data s x y ev rec Eq B)(metered_data s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)as(Nh & (Xh & Ch & _) & Lh & IH).
assert(J:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj Nh(conj(conj Xh(conj Ch(fun _ _=>eq_refl)))(conj Lh IH))).
pose proof(proj1(proj1 IH))as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Root Bs Ts BT ltac:(lia))as Order.
destruct op.
+ destruct(extcodehash_rj input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Site J Sponge U P Body Flow Time)as(X & _ & Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(lookup_tail_metered false input ctxt s0 k _ bal_charge Qz1cfc.hash_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape (proj2 account_tail_meter_checks)
eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) Site J Sponge U P Body Flow Time Al).
+ destruct(balance_rj input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Site J Sponge U P Body Flow Time)as(X & _ & Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(lookup_tail_metered false input ctxt s0 k _ bal_charge bal_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape (proj1 account_tail_meter_checks)
eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) Site J Sponge U P Body Flow Time Al).
+ destruct(extcodesize_rj input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Order Site J Sponge U P Body Flow Time)as(X & _ & Obs).
split;[exact(conj(proj1 X)Obs)|].
destruct size_checks as(_ & Cc & Ka & Kc).
exact(lookup_tail_metered true input ctxt s0 k _ size_charge size_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape (proj1 size_meter_checks) Cc Ka Kc (proj2 size_meter_checks) (fun _=>Order) Site J Sponge U P Body Flow Time Al).
+ assert(Rh:copy_ready h)by exact Ready.
destruct(extcopy_body input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Rh (buffer_data_transfer s h ev eq_refl Buf) Sys (reached_trans _ _ _ _ _ _ RunAt Hit) U P GlobalTime Sponge Order J Body Flow)
as((aa & ak & _ & (X & _ & Obs) & _) & _ & G).
exact(conj(conj(proj1 X)Obs)(G Al)).
}
split;[exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End Qz20cf.

Module Qz20d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20c4 Qz133c Qz20cf Qz2093 Qz20b0 Qz2092 Qz20cc Qz1f4d Qz8b7 Qz1c1f Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2c Qz5d5 Qz10 Qz81 Qz54 Qze3 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.



Import Qz55 Qz3 Qz12c1.
Definition account_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
self_pending s t j bs tx /\
(~cleanup_step s t j ->forall pc,eval s(gas_load(strlit "ev")0)=Some pc ->
forall op,eval(frame_call_state(before_selection s)pc)frame_opcode_fetch<>Some(ValWord(account_opcode op))).

Definition after_accounts:list N:=[71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].

Lemma account_remaining s t j bs tx pc (b:word 8):
account_pending s t j bs tx ->~cleanup_step s t j ->
eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
List.In(w2n b)after_accounts /\ (w2n b=71 ->~selfbalance_ready s bs tx).
Proof.
intros ((Cases & Self) & Exclude) NC Pc Fetch.
destruct Cases as[Done|(_ & p & v & E & F & _ & _ & W)];[contradiction|].
rewrite Pc in E;injection E as <-.
rewrite Fetch in F;injection F as Eq.
assert(Id:w2n b=w2n v).
{ pose proof(w2n_lt b);pose proof(w2n_lt v).
change(dimword 8)with 256 in *;change(dimword 64)with 18446744073709551616 in Eq.
now rewrite !N.mod_small in Eq by lia. }
rewrite <-Id in W;unfold w2w in Fetch;split.
- destruct W as[H|[H|[H|[H|H]]]].
+ exfalso;apply(Exclude NC pc Pc ReadBalance);now rewrite <-H in Fetch.
+ exfalso;apply(Exclude NC pc Pc ReadSize);now rewrite <-H in Fetch.
+ exfalso;apply(Exclude NC pc Pc ReadCopy);now rewrite <-H in Fetch.
+ exfalso;apply(Exclude NC pc Pc ReadHash);now rewrite <-H in Fetch.
+ exact H.
- intros Code;apply(Self NC pc Pc);now rewrite Code in Fetch.
Qed.

Definition account_meter_steps (start head:state 64 HostMemory.HostMemory) cut bs tx:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
account_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem account_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
account_meter_steps start head cut bs tx ->self_meter_steps start head cut bs tx.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(cleanup_step(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- pose proof(proj1 Pending)as[Done|(_ & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
destruct(classical_dec(exists op,eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(account_opcode op))))as[(op & Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as <-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & C) & _) & _ & Ix & Warm & _).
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
Qed.
End Qz20d0.

Module Qz20d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20c4 Qz133c Qz20cf Qz2093 Qz20b0 Qz2092 Qz20cc Qz1f4d Qz8b7 Qz1c1f Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2c Qz5d5 Qz10 Qz81 Qz54 Qze3 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.



Import Qz2ac Qz55 Qz3.
Import Qz20ab Qz20d0 Qzd7b BBCopy Qz189f Qz12c1 Qz63 Qz20cb Qz127b Qz15af Qz15ac.

Definition after_logs:list N:=[71;84;85;93;240;241;242;244;245;250;255].

Lemma log_partition n:List.In n after_accounts ->~160<=n<=164 ->List.In n after_logs.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>((160<=?x)&&(x<=?164))||existsb(N.eqb x)after_logs)after_accounts=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply andb_true_iff in H as(L & U);apply N.leb_le in L,U;contradiction Ex;auto.
- apply existsb_exists in H as(x & In & E);apply N.eqb_eq in E;now subst x.
Qed.

Definition log_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)after_logs /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Definition log_meter_steps (start head:state 64 HostMemory.HostMemory) cut bs tx:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
log_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem log_meter_sound start head cut bs pl rows n bo arr tx log buf address msg fence first lo:
mapped start ->reached Qz1e.entry_call start driver head ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
log_meter_steps start head cut bs tx ->account_meter_steps start head cut bs tx.
Proof.
intros M Root Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Pending))as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In & Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (log_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & _) & _) & _).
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
Qed.
End Qz20d1.

Module Qz20d2.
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
Import Qz1af8 Qz20c4 Qz1bf7 Qz20a6 Qz20c5 Qz8b7 Qz1afc Qz3 Qz1c1f Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1305 Qz20c6 Qz12bc Qz473 Qz1582 Qz1b51 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz5d5 Qz10 Qz476 Qz81 Qz165f Qze3 Qz5 Qz1cf9 Qz1e Qzc Qz3c3 Qz1595 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import Qz1c27 Qz152d Qz1387 Qz1528 Qz1388 Qz1bf4 Qzde Qze97 Qz6ac Qz8f2 Qzd52 Qzdf7.

Example tstore_route:exists cost,dispatch_route(n2w 93)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_tstore"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Theorem tstore_dispatch_metered {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP guest_table(strlit "op_tstore")=Some([],(function_body guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 93)))).
pose proof(rt_same s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 93))=(r,z) ->finish_or_error r ->
bank_words s z ev rec /\metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 93)) z _ _ _
(fun x=>bank_words s x ev rec /\metered_stack s x ev rec) r tstore_route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq (B & C);exact(conj(bank_words_data s x y ev rec Eq B)(metered_data s x y ev rec Eq C)).
- intros y o Body Flow.
exact(tstore_metered h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready (proj1(proj1(proj1 Live))) Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
split;[exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End Qz20d2.

Module Qz20d3.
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
Import Qz1bf4 Qz20d2 Qz3 Qz17c Qz138d Qz189e Qz138b Qz1529 Qz1527 Qzfb0 Qz1a9 Qzde Qz152c Qz1aac Qzd52 Qz138f Qz18 Qz2c Qz2ac Qz5d5 Qze1 Qz8c7 Qz81 Qze3 Qz138e Qze97 Qz5 Qz1e Qz3c3.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.





Theorem initialized_tstore_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Base Sys Path Time U P Journal After Fr Gap Live R Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_premises input ctxt s0 k sys lower bs tx D Sys Time U P Bs0 Order)
as(log0 & bo0 & Before & _ & _ & Globals).
destruct(Globals _ _(reached_root _ _))as(J0 & _);rewrite Journal in J0;injection J0 as <-.
destruct(Globals _ _ Path)as(J & Cap & Sk & _).
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
exact(tstore_dispatch_metered s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site) Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)
Hi Before After J Cap Sk Order Fetch Run).
Qed.
End Qz20d3.

Module Qz20d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2093 Qz20b0 Qz20d1 Qz20c4 Qz2092 Qz1bf4 Qz20cc Qz20d3 Qz1f4d Qz8b7 Qz3 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz1305 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.






Definition after_tstore:list N:=[71;84;85;240;241;242;244;245;250;255].
Lemma tstore_partition n:List.In n after_logs ->n<>93 ->List.In n after_tstore.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(93=?x)||existsb(N.eqb x)after_tstore)after_logs=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x & In & E);apply N.eqb_eq in E;now subst x.
Qed.

Definition tstore_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)after_tstore /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Definition tstore_meter_steps (start head:state 64 HostMemory.HostMemory) cut bs tx:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
tstore_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem tstore_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
tstore_meter_steps start head cut bs tx ->log_meter_steps start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Journal After Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (tstore_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_ & _ & Ix & _).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in TimeSys;exact(N.le_trans _ _ _ TimeSys(evaluate_clock _ _ _ _ E)). }
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(initialized_tstore_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first lower
D M Base Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) Low U P Journal After Fr Gap A (proj1(proj1(proj2 IH))) Fe Call).
Qed.
End Qz20d4.

Module Qz20d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz2093 Qz20b0 Qz20c4 Qz2092 Qz1bf4 Qz20cc Qz1eea Qz20c8 Qz20d4 Qz1f4d Qz8b7 Qz3 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2c Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Definition after_sload:list N:=[71;85;240;241;242;244;245;250;255].
Lemma sload_partition n:List.In n after_tstore ->n<>84 ->List.In n after_sload.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(84=?x)||existsb(N.eqb x)after_sload)after_tstore=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x & In & E);apply N.eqb_eq in E;now subst x.
Qed.

Definition sload_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)after_sload /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Definition sload_meter_steps (start head:state 64 HostMemory.HostMemory) cut bs tx:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.

(* A cache obligation only for SLOAD dispatches on active, continuing iterations. *)
Definition sload_cache_steps (start head:state 64 HostMemory.HostMemory) cut bs pl rows n bo arr tx log buf msg fence first:=
forall x y en u,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->reached frame_iteration(dec_clock x)frame_dispatch_call en ->
eval en frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->clock y<=clock u ->
sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.

Theorem sload_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
sload_cache_steps start head cut bs pl rows n bo arr tx log buf msg fence first ->sload_meter_steps start head cut bs tx ->tstore_meter_steps start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Earlier Cache Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_ & _ & Ix & Warm & _).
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
rewrite Frame;exact(Cache x y en u Prefix On Run Next Time LocalSite Fe Call TimeU).
Qed.
End Qz20d5.

Module Qz20d6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.

Import panLang.
Import Qz1f34 Qz1f32 Qzd4 Qz4a Qz378 Qz1390 Qz670 Qzc08 Qzc0d.
Open Scope N_scope.

(* The interval below the cache contains the root and every live node.
   This also carries the cache handle, even if its arrays move. *)
Lemma cache_bounded_frame {F}(s t:state 64 F) ws bs lo hi tab:
cache_bounded_forest s ws bs lo hi ->
memory s(ws+n2w 32)%w=panSem.Word tab ->
w2n ws+40<=w2n tab ->
(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->
cache_bounded_forest t ws bs lo hi.
Proof.
intros(q & bound & kinds & live & child & Slot & Gap & Before & Graph) H Span Keep.
rewrite Slot in H;injection H as <-.
pose proof Graph as(Root & Fit & (Blocks & Tags & Values) & Sep & In & End).
assert(W:forall a,forest_cells ws lo hi kinds live a ->memory t a=memory s a).
{ intros a C;pose proof(forest_cell_span s ws bs lo hi bound kinds live child a Graph C);apply Keep;lia. }
exists q,bound,kinds,live,child.
split;[rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia|].
split;[exact Gap|split;[exact Before|]].
split;[rewrite W;[exact Root|now left]|split;[exact Fit|split;[|exact(conj Sep(conj In End))]]].
split;[exact Blocks|split].
- apply(holds_local _ (memory s) (memory t));[intros a C;apply W;right;left;exact C|exact Tags].
- apply(holds_local _ (memory s) (memory t));[intros a C;apply W;right;right;exact C|exact Values].
Qed.

Lemma cache_bounded_writes {F}(s t:state 64 F)ws bs lo hi hp item:
cache_bounded_forest s ws bs lo hi ->witness_storage_cache s hp ws item ->
(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a<>memory s a ->
exists b len,instance_segments item b len /\contained_word b len a) ->
cache_bounded_forest t ws bs lo hi.
Proof.
intros Forest (_ & (_ & Slot) & _ & Span & Ready) Writes.
unfold gas_cell in Slot.
pose proof Forest as(tab & bound & kinds & live & child & T & Gap & _).
rewrite Slot in T;injection T as <-.
apply(cache_bounded_frame s t ws bs lo hi _ Forest Slot Span).
intros a L U;apply NNPP;intro Bad.
destruct(Writes a L ltac:(lia) Bad)as(b & len & Seg & C).
pose proof(instance_segment_after_header s hp item Ready b len Seg).
unfold contained_word in C;lia.
Qed.
End Qz20d6.

Module Qz20d7.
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
Import Qz1c6 Qz1f24 Qz3 Qz1 Qze0 Qz67 Qz1067 Qz81 Qz54 Qz148a Qz679 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit := (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load (Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup := (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup")
[panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss := (Seq record_call after_storage_mark).

Local Abbreviation original:=(function_body guestFn_get_storage_original).
Local Abbreviation created_hit:=(If(Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).
Definition original_lookup:=match original with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.

Lemma skip_uncreated {F} root (start s t:state 64 F) tail val:
reached root start (Seq created_hit tail) s ->evaluate(Seq created_hit tail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s (Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.

Theorem original_read_split {F} root (start s t:state 64 F) addr val:
reached root start original s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(original,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
rewrite C in L.
pose proof(ProofBatch0068.Qz148a.replay_readers_sound (strlit "htab_has") eq_refl vs p ls rt L
(set_locals ls(dec_clock s)) mid (Some(panSem.Return v)) C Get)as First.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(skip_uncreated root start after last original_lookup val Post Tail)as[Same|(Visit0 & More)].
{ left;exact(eq_trans Same First). }
assert(C0:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(returned_bind_state _ _ _ _ _ _ _ _ More)as(va & pa & la & ra & value & ma & final & Aa & La & Read & Rest & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Visit0 More)as(vb & pb & lb & rb & vb1 & mb & final1 & Ab & Lb & _ & Read1 & Visit1 & Rest1).
rewrite Aa in Ab;injection Ab as <-;rewrite La in Lb;injection Lb as <- <- <-;rewrite Read in Read1;injection Read1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C0 D La)as ->.
lazymatch type of Rest with evaluate(_,?st)=_=>set(step:=st)in * end.
assert(K2:has_word step(strlit "addr")addr)by(unfold step,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Frame2:state_frame step=state_frame s)by exact(eq_trans(storage_lookup_return_frame (set_locals la(dec_clock after)) ma value C0 Read)First).
destruct(skip_missed_lookup root start step final miss val Visit1 Rest)as[Same|(SeqVisit & Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=guest_table)by(change(code ma=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Read);exact C0).
destruct(returning_sequence record_call _ _ _ _ eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start after_storage_mark before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call step before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:Qz81.entry_call step (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,final,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K2|auto]]]]].
Qed.
End Qz20d7.

Module Qz20d8.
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
Import Qz181f Qz182c Qz1ef7 Qz8b7 Qz1c05 Qz1850 Qz16b5 Qz44f Qz184e Qz4a Qzd52 Qz5 Qz670 Qz140e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma storage_read_bounds {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L hp:
let builder:=BuilderKeyBuffer buf in
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
forall b len,storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\(forall a,contained_word b len a ->w2n pl<=w2n a).
Proof.
intros builder Gs Rs H Sponge PL BL After O BA b len I.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(h & old & fresh & warm & P & Al & Limit & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
assert(Pl88:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
assert(J:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(early_below_heap s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs)) H (bo+n2w 64)%w ltac:(unfold system_early_catalog_cells;cbn[List.In];tauto))as B.
rewrite frame_slot_offset in B by(pose proof(w2n_lt arr);lia);lia. }
destruct I as[[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & Live & Sg)]]]]|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
try solve[unfold contained_word;repeat split;intros;lia].
destruct Live as(q & os & fs & ws & Data).
destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H
ltac:(left;exists q,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
split;[exact Lb|split;[exact Sz|split;[exact Hi|]]].
intros a C.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ do 4 right;exists r,b,len;split;[left;exists q,os,fs,ws,L;exact Data|auto]. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B;lia.
Qed.
End Qz20d8.

Module Qz20d9.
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
Import alignment.
Import Qz1c13 Qz1f1e Qz1ef7 Qz156b Qz1386 Qz1321 Qz670 Qzc08 Qz8f2 Qz159 Qz4f Qzc0d.
Open Scope N_scope.

(* The witness writer must avoid the two temporary keys as well as the
   actual rows in use. Its own arrays are free to relocate. *)
Definition storage_resume_regions {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb b len:=
storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L b len \/
(b=block_key_address bs /\len=64) \/ (b=kb /\len=32).

Lemma resume_regions_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
apart_from(storage_resume_regions s bs pl rows n bo arr tx log builder msg fence first L kb)item.
Proof.
intros C G b len c k [I|[(-> & ->)|(-> & ->)]] Seg.
- exact(storage_cache_gap_at s bs pl rows n bo arr tx log builder msg fence first L ws item kb C G b len c k I Seg).
- destruct(proj1(proj2 C)c k(or_intror Seg));[right|left];assumption.
- destruct(proj1(proj2(proj2 C))c k(or_intror Seg));[right|left];assumption.
Qed.

Theorem resume_export {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item hp:
let X:=storage_resume_regions s bs pl rows n bo arr tx log builder msg fence first L kb in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
heap_ptr_at s hp ->(forall stop,heap_ptr_at t stop ->aligned 3 stop) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(exists stop next,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws next /\apart_from X next /\
forall b len a,storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L b len ->
contained_word b len a ->memory t a=memory s a) ->
exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next.
Proof.
intros X ((h & _ & _ & _ & Low & _) & Key & Kb & hq & old & fresh & warm & Lay & Sep)
Ext H Al Bs Ts D B (stop & next & P & Span & Ready & Away & Keep).
pose proof(heap_fold s hp hq H (proj1 Lay))as E;subst hq.
assert(Own:forall r,List.In r(L++(old++fresh)++warm) ->forall b len,instance_segments r b len ->storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L b len).
{ intros r I b len Sg;left;do 4 right;exists r;split;[exists hp,old,fresh,warm;exact(conj Lay(conj Ext I))|exact Sg]. }
exists next;split.
- split;[exists stop;exact(conj P(conj(Al stop P)(conj(proj2 Span)(conj Low Ready))))|].
split.
+ intros b len [Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) Sg);[right|left];assumption.
+ split.
* intros b len [Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) Sg);[right|left];assumption.
* exists stop,old,fresh,warm;split.
-- apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay P (Al stop P) Span Bs Ts D B).
intros a [C|[C|[C|(r & b & len & I & Sg & C)]]].
++ apply(Keep bs 80 a);[left;left;auto|exact C].
++ apply(Keep tx 72 a);[left;right;left;auto|exact C].
++ apply(Keep msg 176 a);[left;right;right;left;auto|exact C].
++ exact(Keep b len a (Own r (in_or_app _ _ _(or_intror I)) b len Sg) C).
-- intros r I c k b len [Ws|Sg] Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
destruct(Away b len c k (or_introl (Own r (in_or_app _ _ _(or_intror I)) b len Rw)) Sg);[right|left];assumption.
- intros b len c k Part Sg;apply(Away b len c k);[|exact Sg].
destruct Part as[A|[A|[A|[A|[A|[A|[A|(r & I & Rw)]]]]]]];try solve[left;unfold storage_read_regions;tauto].
left;exact(Own r (in_or_app _ _ _(or_introl I)) b len Rw).
Qed.
End Qz20d9.

Module Qz20da.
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
Import Qz3 Qz14b Qz81 Qz54 Qz150f Qz5 Qz1010 Qz1073 Qzbcb Qz1d13.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation empty_hit:=(If(Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).


Lemma skip_empty_root {F} root (start s t:state 64 F) tail val:
reached root start (Seq empty_hit tail) s ->evaluate(Seq empty_hit tail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s (Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.


Definition trie_suffix:=match cache_reader_body with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q)))=>q
| _=>Skip end.
Local Abbreviation trie_call:=(DecCall(strlit "node") One (strlit "ws_storage_trie")[Var Local(strlit "root")]trie_suffix).

Theorem trie_route {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->
exists x z v,reached cache_reader_body s storage_root_body x /\state_frame x=state_frame s /\
evaluate(storage_root_body,x)=(Some(panSem.Return v),z) /\
(state_frame t=state_frame z \/exists e y u last out,
reached cache_reader_body s cache_body e /\state_frame e=state_frame z /\
evaluate(cache_body,e)=(Some(panSem.Return out),y) /\
reached cache_reader_body s trie_suffix u /\state_frame u=state_frame y /\
evaluate(trie_suffix,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last).
Proof.
intros C Run.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & ->).
assert(Decl:exists ps sh,FLOOKUP guest_table(strlit "ws_storage_root_of")=Some(ps,(storage_root_body,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Decl as(ps & sh & D).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exists(set_locals ls(dec_clock s)),z,v;split;[eapply reached_child;[apply reached_root|eapply bound_run;exact En]|].
split;[reflexivity|split;[exact Get|]].
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in * end.
assert(Cm:code m=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(returning_local_binding _ _ _ _ _ m last ret Tail)as(b2 & ls2 & rt2 & ev & mid & fin & En2 & Eq & Edge2 & Tail2 & ->).
assert(Dec:exists ps sh,FLOOKUP guest_table(strlit "memeq")=Some(ps,(function_body guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Dec as(ps2 & sh2 & D2).
pose proof En2 as(vs2 & _ & L2 & _);unfold lookup_code in L2;rewrite Cm,D2 in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _|discriminate L2].
pose proof(comparison_preserves_frame (set_locals ls2(dec_clock m)) mid _ Cm Eq)as Frame.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Path:reached cache_reader_body s (Seq empty_hit trie_call)u).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(lchild_child _ _ _ _ Edge)]|exact(lchild_child _ _ _ _ Edge2)]. }
destruct(skip_empty_root _ _ u fin trie_call ret Path Tail2)as[Same|(At & More)].
- left;exact(eq_trans Same Frame).
- right.
destruct(returning_local_binding _ _ _ _ _ u fin ret More)as(b3 & ls3 & rt3 & out & y & done_ & En3 & Read & Edge3 & End & ->).
assert(Cu:code u=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Eq);exact Cm).
pose proof En3 as(vs3 & _ & L3 & _);unfold lookup_code in L3;rewrite Cu,cache_decl in L3;destruct(_ && _)%bool in L3;[injection L3 as <- _ _|discriminate L3].
lazymatch type of End with evaluate(_,?st)=_=>exists(set_locals ls3(dec_clock u)),y,st,done_,out end.
split;[eapply reached_child;[exact At|eapply bound_run;exact En3]|].
split;[exact Frame|split;[exact Read|split;[exact(reached_child _ _ _ _ _ _ At(lchild_child _ _ _ _ Edge3))|]]].
exact(conj eq_refl(conj End eq_refl)).
Qed.
End Qz20da.

Module Qz20db.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzab2 Qz4f7 Qz40 Qz197 Qz1072 Qz8f Qz389 Qz7 Qz41a Qz44f Qz4f Qz159 Qz81 Qze1 Qz67 Qz1c6 Qz1c Qz51 Qz18 Qz5 Qz3 Qz17c Qz889 Qz1070 Qze0 Qz61c Qz173 Qz150 Qz890 Qz1.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition fresh_account_hash:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq account_hash Skip).
Definition account_leaf_prefix:=DecCall(strlit "mark")One(strlit "heap_mark")[]fresh_account_hash.
Local Definition account_hash_callees:=Eval vm_compute in grow_preparation 12[strlit "keccak256"].
Local Definition account_hash_member f:=existsb(fun k=>bool_decide(f=k))account_hash_callees.
Local Example hash_keeps_heap_checked:
forallb(Qz17c.entry_ok(strlit "heap_ptr")account_hash_member)(functions guestAst)=true /\
keeps_key(strlit "heap_ptr")account_hash_member account_hash=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example account_hash_decl:
FLOOKUP guest_table(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma account_hash_keeps_heap {F}(s t:state 64 F):
code s=guest_table ->evaluate(account_hash,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros C E.
exact(run_keeps_key _ _ (proj1 hash_keeps_heap_checked) (account_hash,s) C
(proj2 hash_keeps_heap_checked) _ _ E).
Qed.

Theorem account_leaf_prefix_keeps_words {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(account_leaf_prefix,s)=(None,t) ->
heap_ptr_at t(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Heap Limit Scratch Run.
destruct(normal_bind _ _ _ _ _ s t Run)
as(args & body & ls & shape & val & mid & last & Args & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry Look)as ->.
assert(MarkValue:eval(set_locals ls(dec_clock s))(Var Global(strlit "heap_ptr"))=Some(ValWord hp))
by exact Heap.
destruct(encoding_return _ _ _ _ _ MarkValue Mark)as(-> & ->).
lazymatch type of Tail with evaluate(_,?u)=_=>set(alloc_entry:=u)in * end.
unfold fresh_account_hash in Tail.
destruct(normal_bind _ _ _ _ _ _ _ Tail)
as(vs & alloc & locals_alloc & rt & dst & allocated & after_hash & Actual & Lookup & Alloc & HashThenSkip & ->).
destruct(seq_done _ _ _ _ HashThenSkip)as(hashed & Hash & SkipRun).
rewrite evaluate_eqn in SkipRun;injection SkipRun as <-.
change(Some[ValWord(n2w 32)]=Some vs)in Actual;injection Actual as <-.
unfold lookup_code in Lookup;change(code alloc_entry)with(code s)in Lookup.
rewrite(proj1 M),alloc_lookup_fields in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocator:=u)in * end.
destruct(heap_alloc_return allocator allocated (n2w 32)dst(proj1 M)eq_refl Alloc)
as(base & Base & Room & Top & -> & Mem & G).
change(heap_ptr_at s base)in Base;unfold heap_ptr_at in Heap,Base;rewrite Heap in Base;injection Base as <-.
lazymatch type of Hash with evaluate(_,?u)=_=>set(hash_entry:=u)in * end.
assert(Ch:code hash_entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
assert(Out:has_word hash_entry(strlit "h")hp)by apply bind_same.
assert(Sh:keccak_scratch_layout hash_entry sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout in *;change(globals hash_entry)with(globals allocated).
rewrite G,!FLOOKUP_UPDATE;exact Scratch. }
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)
as(values & digest & formals & result_shape & ret & fin & HArgs & HLook & Call & _ & ->).
pose proof HLook as EntryLook.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ch account_hash_decl HLook)as ->.
assert(Entry:Qz81.entry_call hash_entry(strlit "keccak256")(reader_hash_args(strlit "addr")20)hash_body formals result_shape).
{ exists values;split;[exact HArgs|split;[exact EntryLook|exact(returned_discard_has_clock _ _ _ _ Hash)]]. }
pose proof(account_hash_keeps_heap hash_entry _ Ch Hash)as KeepsHeap.
split.
- change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32)))).
change(FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals allocated)(strlit "heap_ptr"))in KeepsHeap.
rewrite KeepsHeap,G,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Room Limit)Top)|].
intros a Above Below.
change(memory fin a=memory s a).
assert(Len:20<2^64)by(change(20<18446744073709551616);lia).
assert(Fits:w2n hp+32<=w2n heap_limit).
{ specialize(Room Limit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room;lia. }
pose proof(reader_hash_older_word hash_entry fin (strlit "addr")20 hp a formals result_shape ret
Ch Len Out Below Fits Above Sh Entry Call)as Kept.
change(memory fin a=memory allocated a)in Kept.
exact(eq_trans Kept(f_equal(fun m=>m a)Mem)).
Qed.

Local Definition account_prefix_callees:=
Eval vm_compute in grow_preparation 12[strlit "heap_mark";strlit "alloc";strlit "keccak256"].
Local Definition account_prefix_member f:=existsb(fun k=>bool_decide(f=k))account_prefix_callees.

Local Example prefix_key_checks k:
k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->
forallb(Qz17c.entry_ok k account_prefix_member)(functions guestAst)=true /\
keeps_key k account_prefix_member account_leaf_prefix=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.

Theorem account_prefix_keeps_key {F}(s t:state 64 F)k:
k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->
code s=guest_table ->evaluate(account_leaf_prefix,s)=(None,t) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros K C Run;destruct(prefix_key_checks k K)as(Closed & Rule).
exact(run_keeps_key k _ Closed (account_leaf_prefix,s) C Rule _ _ Run).
Qed.
End Qz20db.

Module Qz20dc.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Qzbd1 Qz973 Qz930 Qz313 Qz425 Qz440 Qz1 Qz378.

Open Scope N_scope.

Local Lemma evaluated_walk_cell {F}(s:state 64 F) node off w:
has_word s(strlit "node")node ->
eval s(trie_node_read off)=Some(ValWord w) ->
memory s(node+n2w off)%w=panSem.Word w.
Proof.
intros N Read.
destruct(loaded_value_address _ _ _ Read)as(addr & Value & _ & Word).
unfold trie_node_address in Value;cbn[eval extra.OPT_MMAP]in Value;rewrite N in Value.
change(Some(ValWord(node+(n2w off+n2w 0))%w)=Some(ValWord addr))in Value.
rewrite(proj1 WORD_ADD_0)in Value;injection Value as <-;exact Word.
Qed.

Lemma trie_walk_tag_from_graph {F}(s:state 64 F) kinds live node tag:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->
has_word s(strlit "node")node ->
eval s(trie_node_read 0)=Some(ValWord tag) ->
tag=trie_block_tag(kinds node).
Proof.
intros Graph Live N Read.
pose proof(evaluated_walk_cell s node 0 tag N Read)as Value.
rewrite(proj1 WORD_ADD_0)in Value.
destruct(Graph node Live)as(Tag & _);rewrite Value in Tag;exact Tag.
Qed.

Lemma trie_walk_extension_child {F}(s:state 64 F) kinds live node child:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=extension_block ->
has_word s(strlit "node")node ->
eval s(trie_node_read 48)=Some(ValWord child) ->
live_child live child.
Proof.
intros Graph Live Kind N Read.
pose proof(evaluated_walk_cell s node 48 child N Read)as Value.
destruct(Graph node Live)as(_ & Edges);rewrite Kind in Edges.
cbn[stored_edges]in Edges;rewrite Value in Edges;exact Edges.
Qed.

Definition trie_walk_digit_address:exp 64:=Op asm.Add[Var Local(strlit "nibs");Var Local(strlit "pos")].
Definition trie_walk_digit:exp 64:=LoadByte trie_walk_digit_address.
Definition trie_walk_branch_address:exp 64:=
Op asm.Add[Var Local(strlit "node");Const(n2w 32);
Panop Mul[trie_walk_digit;Const(n2w 8)]].
Definition trie_walk_branch_child:exp 64:=panLang.Load One trie_walk_branch_address.

Lemma trie_walk_branch_address_value {F}(s:state 64 F) node digit:
has_word s(strlit "node")node ->
eval s trie_walk_digit=Some(ValWord digit) ->
eval s trie_walk_branch_address=Some(ValWord(Qz425.slot_address node(w2n digit))).
Proof.
intros N Byte.
unfold trie_walk_branch_address;remember trie_walk_digit as digit_expr in *;cbn[eval extra.OPT_MMAP];rewrite N,Byte.
change(Some(ValWord(node+(n2w 32+(digit*n2w 8+n2w 0)))%w)=
Some(ValWord(Qz425.slot_address node(w2n digit)))).
unfold Qz425.slot_address.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n digit) at 1.
rewrite word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Lemma trie_walk_branch_child_from_graph {F}(s:state 64 F) kinds live node digit child:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->
eval s trie_walk_digit=Some(ValWord digit) ->w2n digit<16 ->
eval s trie_walk_branch_child=Some(ValWord child) ->
live_child live child.
Proof.
intros Graph Live Kind N Byte Bound Read.
destruct(loaded_value_address _ _ _ Read)as(addr & A & _ & Cell).
rewrite(trie_walk_branch_address_value s node digit N Byte)in A;injection A as <-.
destruct(Graph node Live)as(_ & Edges);rewrite Kind in Edges.
specialize(Edges(w2n digit)Bound);unfold slot_at in Edges;rewrite Cell in Edges;exact Edges.
Qed.

Import Qz911 Qz913.
Lemma trie_walk_digit_from_key {F}(s:state 64 F) nibs pos len:
has_word s(strlit "nibs")nibs ->has_word s(strlit "pos")pos ->
nibble_prefix s nibs len ->w2n pos<len ->
exists digit,eval s trie_walk_digit=Some(ValWord digit) /\w2n digit<16.
Proof.
intros N P Prefix In.
destruct(small_nibble_index s (nibs+pos)%w ltac:(rewrite <-(n2w_w2n pos);exact(Prefix(w2n pos)In)))
as(i & Bound & Read).
assert(A:eval s trie_walk_digit_address=Some(ValWord(nibs+pos)%w)).
{ unfold trie_walk_digit_address;cbn[eval extra.OPT_MMAP];rewrite N,P.
change(Some(ValWord(nibs+(pos+n2w 0))%w)=Some(ValWord(nibs+pos)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
exists(n2w i);split.
- unfold trie_walk_digit;cbn[eval];rewrite A;exact Read.
- rewrite w2n_n2w,N.mod_small;[exact Bound|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qz20dc.

Module Qz20dd.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbd1 Qz20dc Qz973 Qz930 Qz378 Qz913 Qz150 Qz1 Qz3 Qz5 Qz1c Qz40 Qz9a Qz94 Qz544 Qz1c5 Qz64 Qz54 Qz14b Qz42 Qz4a.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition trie_walk_loop:prog 64:=
match trie_walk_body with Dec _ _ _ (Seq lp _)=>lp|_=>panLang.Skip end.
Definition trie_walk_iteration:prog 64:=
match trie_walk_loop with While _ p=>p|_=>panLang.Skip end.
Definition trie_walk_node_guard:exp 64:=
Cmp NotEqual (Var Local(strlit "node")) (Const(n2w 0)).
Example trie_walk_loop_checked:trie_walk_loop=While trie_walk_node_guard trie_walk_iteration.
Proof. reflexivity. Qed.

Definition walk_cursor {F}(s:state 64 F) live nibs len:Prop:=
exists node pos,has_word s(strlit "node")node /\live_child live node /\
has_word s(strlit "pos")pos /\w2n pos<=w2n len /\
has_word s(strlit "nibs")nibs /\has_word s(strlit "nlen")len.

Local Lemma normal_skips_terminal {F}(s t:state 64 F) g pat:
ends_path pat=true ->evaluate(If g pat panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:Eval;try discriminate Run.
destruct(negb _)eqn:Take.
- exfalso;exact(ends_path_sound pat End s t Run).
- apply Bool.negb_false_iff in Take;apply bool_decide_spec in Take;subst w.
rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.

Local Lemma eval_walk_local_cmp {F}(s:state 64 F) nm v lit op:
has_word s nm v ->
eval s(Cmp op (Var Local nm)(Const lit))=
Some(ValWord(if word_cmp op v lit then n2w 1 else n2w 0)).
Proof. intro Word;cbn[eval];rewrite Word;reflexivity. Qed.

Local Lemma walk_normal_node_assignment {F}(s t:state 64 F) e:
evaluate(Assign Local(strlit "node")e,s)=(None,t) ->
exists v,eval s e=Some v /\t=set_var(strlit "node")v s.
Proof. intro E;destruct(assignment_state _ _ _ _ E)as(v & A & ->);exists v;auto. Qed.

Local Lemma if_word_one {F} g yes no (s:state 64 F):
eval s g=Some(ValWord(n2w 1)) ->evaluate(If g yes no,s)=evaluate(yes,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;try rewrite fix_clock_evaluate;reflexivity. Qed.

Local Example walk_memeq_declaration:
FLOOKUP guest_table(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(function_body guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma extended_walk_comparison {F}(s t:state 64 F) arguments tail:
code s=guest_table ->
evaluate(DecCall(strlit "eq2")One(strlit "memeq")arguments tail,s)=(None,t) ->
exists entry value last,
code entry=guest_table /\state_frame entry=state_frame s /\
locals entry=locals s |+ (strlit "eq2",value) /\
evaluate(tail,entry)=(None,last) /\t=leave_local s last(strlit "eq2").
Proof.
intros Code Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & value & compared & last & _ & Lookup & Compare & Tail & ->).
unfold lookup_code in Lookup;rewrite Code,walk_memeq_declaration in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
set(entry:=set_var(strlit "eq2")value(set_locals(locals s)compared))in *.
lazymatch type of Compare with evaluate(_,?input)=_=>
pose proof(comparison_preserves_frame input compared _ Code Compare)as Frame end.
exists entry,value,last;repeat split;try reflexivity.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Code).
- exact Frame.
- exact Tail.
Qed.

Definition trie_walk_branch_step:prog 64:=
match trie_walk_iteration with Dec _ _ _ (Seq _ (Seq _ (If _ _ p)))=>p
| _=>panLang.Skip end.

Theorem normal_trie_branch_step {F}(s t:state 64 F) kinds live node nibs pos len:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "pos")pos ->w2n pos<=w2n len ->
has_word s(strlit "nibs")nibs ->has_word s(strlit "nlen")len ->
nibble_prefix s nibs(w2n len) ->
evaluate(trie_walk_branch_step,s)=(None,t) ->walk_cursor t live nibs len.
Proof.
intros Graph Live Kind N P Range Nibs Len Key Run.
destruct(seq_done _ _ _ _ Run)as(u & AtEnd & Body).
lazymatch type of AtEnd with evaluate(If ?g ?pat _,_)=_=>
destruct(normal_skips_terminal s u g pat eq_refl AtEnd)as(Guard & ->)end.
assert(Within:w2n pos<w2n len).
{ cbn[eval]in Guard;rewrite P,Len in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(pos=len))eqn:Equal;[discriminate Guard|].
destruct(N.eq_dec(w2n pos)(w2n len))as[Eq|Ne];[|lia].
assert(W:pos=len)by(rewrite <-(n2w_w2n pos),<-(n2w_w2n len),Eq;reflexivity).
pose proof(proj2(bool_decide_spec _) W)as Yes;congruence. }
destruct(seq_done _ _ _ _ Body)as(u & AssignChild & Increment).
change(evaluate(Assign Local(strlit "node")trie_walk_branch_child,s)=(None,u))in AssignChild.
destruct(walk_normal_node_assignment _ _ _ AssignChild)as(v & Read & ->).
destruct(scalar_load_word _ _ _ Read)as(child & ->).
destruct(trie_walk_digit_from_key s nibs pos (w2n len) Nibs P Key Within)as(digit & D & B).
pose proof(trie_walk_branch_child_from_graph s kinds live node digit child Graph Live Kind N D B Read)as Child.
destruct(assignment_state _ _ _ _ Increment)as(v & R & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in R;rewrite FLOOKUP_UPDATE,P in R.
change(Some(ValWord(pos+(n2w 1+n2w 0))%w)=Some v)in R.
rewrite(proj1 WORD_ADD_0)in R;injection R as <-.
exists child,(pos+n2w 1)%w;repeat split;try assumption;
try(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity).
rewrite frame_slot_offset;pose proof(w2n_lt len);lia.
Qed.

Definition trie_walk_extension_step:prog 64:=
match trie_walk_iteration with Dec _ _ _ (Seq _ (Seq _ (If _ p _)))=>p
| _=>panLang.Skip end.

Local Lemma walk_cursor_leave {F}(s t:state 64 F) live nibs len key:
key<>strlit "node" ->key<>strlit "pos" ->key<>strlit "nibs" ->key<>strlit "nlen" ->
walk_cursor t live nibs len ->walk_cursor(leave_local s t key)live nibs len.
Proof.
intros Dn Dp Db Dl(node & pos & Hn & L & Hp & R & Hb & Hl).
exists node,pos;repeat split;try assumption;apply leave_word;assumption.
Qed.

Theorem normal_trie_extension_step {F}(s t:state 64 F) kinds live node nibs pos len:
code s=guest_table ->
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=extension_block ->
has_word s(strlit "node")node ->has_word s(strlit "pos")pos ->w2n pos<=w2n len ->
has_word s(strlit "nibs")nibs ->has_word s(strlit "nlen")len ->
evaluate(trie_walk_extension_step,s)=(None,t) ->walk_cursor t live nibs len.
Proof.
intros Code Graph Live Kind N P Range Nibs Len Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
destruct(scalar_load_word _ _ _ Read)as(sl & ->).
set(entry:=set_var(strlit "sl")(ValWord sl)s)in *.
destruct(seq_done _ _ _ _ Tail)as(at_call & Guard & Compare).
lazymatch type of Guard with evaluate(If ?g ?pat _,_)=_=>
destruct(normal_skips_terminal entry at_call g pat eq_refl Guard)as(Test & ->)end.
assert(S:has_word entry(strlit "sl")sl)by apply bind_same.
assert(P0:has_word entry(strlit "pos")pos)by(apply bind_other;[discriminate|exact P]).
assert(L0:has_word entry(strlit "nlen")len)by(apply bind_other;[discriminate|exact Len]).
assert(Within:w2n sl<=w2n len-w2n pos).
{ cbn[eval extra.OPT_MMAP]in Test;rewrite S,P0,L0 in Test.
assert(Diff:w2n(len-pos)%w=w2n len-w2n pos)
by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Range]).
change(Some(ValWord(if ((len-pos)<+sl)%w then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 0)))in Test.
rewrite word_lo_w2n in Test;destruct(w2n(len-pos)%w<?w2n sl)eqn:Bound in Test;[discriminate Test|].
apply N.ltb_ge in Bound;rewrite Diff in Bound;exact Bound. }
destruct(extended_walk_comparison entry u _ _ Code Compare)
as(checked & cmp & final & _ & Frame & Loc & Rest & ->).
destruct(seq_done _ _ _ _ Rest)as(next & Check & Updates).
lazymatch type of Check with evaluate(If ?g ?pat _,_)=_=>
destruct(normal_skips_terminal checked next g pat eq_refl Check)as(_ & ->)end.
assert(Old:forall k w,k<>strlit "eq2" ->has_word entry k w ->has_word checked k w).
{ intros k w Diff W;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Sc:has_word checked(strlit "sl")sl)by(apply Old;[discriminate|exact S]).
assert(Pc:has_word checked(strlit "pos")pos)by(apply Old;[discriminate|exact P0]).
assert(Nc:has_word checked(strlit "node")node)
by(apply Old;[discriminate|apply bind_other;[discriminate|exact N]]).
assert(Bc:has_word checked(strlit "nibs")nibs)
by(apply Old;[discriminate|apply bind_other;[discriminate|exact Nibs]]).
assert(Lc:has_word checked(strlit "nlen")len)by(apply Old;[discriminate|exact L0]).
destruct(seq_done _ _ _ _ Updates)as(moved & Advance & MoveNode).
destruct(assignment_state _ _ _ _ Advance)as(v & New & ->).
cbn[eval extra.OPT_MMAP]in New;rewrite Pc,Sc in New.
change(Some(ValWord(pos+(sl+n2w 0))%w)=Some v)in New.
rewrite(proj1 WORD_ADD_0)in New;injection New as <-.
destruct(walk_normal_node_assignment _ _ _ MoveNode)as(v & Next & ->).
destruct(scalar_load_word _ _ _ Next)as(child & ->).
set(middle:=set_var(strlit "pos")(ValWord(pos+sl)%w)checked)in *.
assert(NodeMiddle:has_word middle(strlit "node")node)by(apply bind_other;[discriminate|exact Nc]).
assert(GraphMiddle:holds(trie_graph_assertion kinds live)(memory middle)).
{ change(holds(trie_graph_assertion kinds live)(memory(state_frame checked))).
rewrite Frame;exact Graph. }
pose proof(trie_walk_extension_child middle kinds live node child GraphMiddle Live Kind NodeMiddle Next)as Child.
set(inner_done:=set_var(strlit "node")(ValWord child)middle).
refine(walk_cursor_leave s (leave_local entry inner_done(strlit "eq2")) live nibs len (strlit "sl")
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _).
refine(walk_cursor_leave entry inner_done live nibs len (strlit "eq2")
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _).
unfold inner_done.
exists child,(pos+sl)%w.
split;[apply bind_same|split;[exact Child|]].
split;[apply bind_other;[discriminate|apply bind_same]|].
split.
- unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt len);lia.
- split.
+ apply bind_other;[discriminate|apply bind_other;[discriminate|exact Bc]].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|exact Lc]].
Qed.

Lemma trie_walk_guard_word {F}(s:state 64 F) node:
has_word s(strlit "node")node ->
eval s trie_walk_node_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro N;unfold trie_walk_node_guard;rewrite(eval_walk_local_cmp _ _ _ _ _ N).
cbn[word_cmp];destruct(bool_decide _);reflexivity.
Qed.

Theorem normal_trie_walk_iteration {F}(s t:state 64 F) kinds live nibs len w:
code s=guest_table ->
holds(trie_graph_assertion kinds live)(memory s) ->nibble_prefix s nibs(w2n len) ->
walk_cursor s live nibs len ->
eval s trie_walk_node_guard=Some(ValWord w) ->w<>n2w 0 ->
evaluate(trie_walk_iteration,s)=(None,t) ->walk_cursor t live nibs len.
Proof.
intros Code Graph Key (node & pos & N & Live & P & Range & Nibs & Len) Guard Active Run.
assert(Nonzero:node<>n2w 0).
{ intro Z;subst node;rewrite(trie_walk_guard_word _ _ N)in Guard.
injection Guard as <-;contradiction. }
destruct Live as[Bad|Live];[contradiction|].
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
destruct(scalar_load_word _ _ _ Read)as(tag & ->).
pose proof(trie_walk_tag_from_graph s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in *.
destruct(seq_done _ _ _ _ Tail)as(at_leaf & GuardHash & Choose).
assert(CodeK:code checked=guest_table)by exact Code.
pose proof(mpt_fail_guard _ _ checked at_leaf CodeK GuardHash)as ->.
assert(K:has_word checked(strlit "k")tag)by apply bind_same.
assert(NotHash:tag<>n2w 0).
{ intro Zero;rewrite Zero in K.
lazymatch type of GuardHash with evaluate(If ?g ?ok ?bad,checked)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by
(rewrite(eval_walk_local_cmp _ _ _ _ _ K);reflexivity);
rewrite(if_word_one g ok bad checked Yes)in GuardHash end.
exact(mpt_fail_cannot_finish _ _ _ _ CodeK GuardHash I). }
destruct(seq_done _ _ _ _ Choose)as(at_child & GuardLeaf & Move).
lazymatch type of GuardLeaf with evaluate(If ?g ?pat _,_)=_ =>
destruct(normal_skips_terminal checked at_child g pat eq_refl GuardLeaf)as(Miss & ->)end.
assert(NotLeaf:tag<>n2w 1).
{ intro OneTag;rewrite OneTag in K.
change(eval checked(Cmp Equal(Var Local(strlit "k"))(Const(n2w 1)))=Some(ValWord(n2w 0)))in Miss.
rewrite(eval_walk_local_cmp _ _ _ _ _ K)in Miss;discriminate Miss. }
assert(Nc:has_word checked(strlit "node")node)by(apply bind_other;[discriminate|exact N]).
assert(Pc:has_word checked(strlit "pos")pos)by(apply bind_other;[discriminate|exact P]).
assert(Bc:has_word checked(strlit "nibs")nibs)by(apply bind_other;[discriminate|exact Nibs]).
assert(Lc:has_word checked(strlit "nlen")len)by(apply bind_other;[discriminate|exact Len]).
refine(walk_cursor_leave s u live nibs len (strlit "k")
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _).
destruct(kinds node)eqn:Kind.
- exfalso;apply NotHash;exact Tag.
- exfalso;apply NotLeaf;exact Tag.
- change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by
(rewrite(eval_walk_local_cmp _ _ _ _ _ K);reflexivity);
rewrite(if_word_one g yes no checked Yes)in Move end.
exact(normal_trie_extension_step checked u kinds live node nibs pos len
CodeK Graph Live Kind Nc Pc Range Bc Lc Move).
- change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_ =>
assert(No:eval checked g=Some(ValWord(n2w 0)))by
(rewrite(eval_walk_local_cmp _ _ _ _ _ K);reflexivity);
rewrite(if_zero g yes no checked No)in Move end.
exact(normal_trie_branch_step checked u kinds live node nibs pos len
Graph Live Kind Nc Pc Range Bc Lc Key Move).
Qed.
End Qz20dd.

Module Qz20de.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbd1 Qzbd0 Qzbd2 Qz973 Qz378 Qz17b Qz318 Qze1 Qz81 Qz1 Qz3 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition walk_store_site (p:prog 64):bool:=
match p with Store _ _|Store32 _ _|StoreByte _ _=>true|_=>false end.
Definition walk_read_helper f:=existsb(fun k=>bool_decide(f=k))(map strlit["memeq";"mpt_fail";"trap_with"]).
Local Example walk_has_no_writes:
forallb(excluded_entry walk_store_site walk_read_helper)(functions guestAst)=true /\
excludes_site walk_store_site walk_read_helper trie_walk_body=true /\
checked_writes trie_walk_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem trie_walk_reached_memory {F}(s t:state 64 F) p:
code s=guest_table ->reached trie_walk_body s p t ->forall a,memory t a=memory s a.
Proof.
intros C E a;destruct walk_has_no_writes as(Closed & Stores & Checked).
apply(reached_memory_cell trie_walk_body s a p t C Checked);[|exact E].
split.
- intros e value u dst v At.
pose proof(excluded_reach walk_store_site walk_read_helper Closed _ _ _ _ C Stores At)as No.
discriminate No.
- intros e value u dst At.
pose proof(excluded_reach walk_store_site walk_read_helper Closed _ _ _ _ C Stores At)as No.
destruct e;discriminate No.
Qed.
End Qz20de.

Module Qz20df.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbd1 Qz20dd Qz20dc Qz973 Qz930 Qz378 Qz3 Qz5 Qz1 Qz4d Qz67 Qz54 Qz150 Qzbd0 Qz14b Qz544 Qzbd2 Qz9a Qz97d Qz1c5.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma direct_trie_return {F}(s t:state 64 F)e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[|discriminate];destruct(_<=?_);intros;congruence.
Qed.

Local Lemma return_from_seq {F}(s t:state 64 F) p q ret:
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
evaluate(p,s)=(Some(panSem.Return ret),t) \/
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[out|]u]eqn:E.
- intros [= <- <-];left;reflexivity.
- intro R;right;exists u;auto.
Qed.

Local Lemma trie_return_is_hit {F}(s t:state 64 F) present ptr len:
present<>n2w 0 ->
evaluate(panLang.Return trie_miss_result,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
False.
Proof.
intros Hit Run;pose proof(direct_trie_return _ _ _ _ Run)as Eq.
apply Hit;injection Eq;intros;congruence.
Qed.

Definition trie_walk_leaf_step:prog 64:=
match trie_walk_iteration with Dec _ _ _ (Seq _ (Seq(If _ p _) _))=>p
| _=>panLang.Skip end.

Theorem returning_trie_leaf_step {F}(s t:state 64 F) kinds live node lo hi present ptr len:
code s=guest_table ->holds(witness_value_slices lo hi kinds live)(memory s) ->
live node ->kinds node=leaf_block ->has_word s(strlit "node")node ->
evaluate(trie_walk_leaf_step,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
present<>n2w 0 ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Values Live Kind N Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(rl & last & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(return_from_seq _ _ _ _ _ Tail)as[Compare|(empty_site & _ & Miss)].
2:{ exfalso;exact(trie_return_is_hit _ _ _ _ _ Hit Miss). }
apply returned_if_yes in Compare.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Compare)
as(args & body & ls & shape & eq & checked & final & _ & L & M & End & ->).
apply returned_if_yes in End.
assert(Decl:FLOOKUP guest_table(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(function_body guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Decl in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
lazymatch type of M with evaluate(_,?input)=_ =>
pose proof(comparison_preserves_frame input checked _ C M)as Frame end.
lazymatch type of End with evaluate(_,?st)=_=>set(result_at:=st) in * end.
assert(Nd:has_word result_at(strlit "node")node)
by(unfold result_at,entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
assert(Kept:holds(witness_value_slices lo hi kinds live)(memory result_at)).
{ change(holds(witness_value_slices lo hi kinds live)(memory(state_frame checked))).
rewrite Frame;exact Values. }
exact(returned_trie_leaf_value result_at lo hi kinds live node present ptr len Kept Live Kind Nd
(direct_trie_return _ _ _ _ End)).
Qed.

Theorem returning_trie_branch_step {F}(s t:state 64 F) kinds live node lo hi present ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live node ->kinds node=branch_block ->has_word s(strlit "node")node ->
evaluate(trie_walk_branch_step,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
present<>n2w 0 ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Values Live Kind N Run Hit.
apply return_path_split in Run;[|reflexivity];destruct Run as[Value|Update].
2:{ exfalso.
lazymatch type of Update with evaluate(?p,_)=_ =>
destruct(reaches_lexical_return p s t _ eq_refl Update)as(e & at_return & Impossible & _ & _)
end.
exact Impossible. }
destruct(returned_decl _ _ _ _ _ _ _ Value)as(v & final & Read & Tail & ->).
destruct(scalar_load_word _ _ _ Read)as(vl & ->).
set(entry:=set_var(strlit "vl")(ValWord vl)s)in *.
assert(V:has_word entry(strlit "vl")vl)by apply bind_same.
assert(NotZero:vl<>n2w 0).
{ intro Z;subst vl.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite V in Tail.
change(evaluate(panLang.Return trie_miss_result,entry)=
(Some(panSem.Return(witness_leaf_value present ptr len)),final))in Tail.
exact(trie_return_is_hit _ _ _ _ _ Hit Tail). }
apply return_path_split in Tail;[|reflexivity];destruct Tail as[Empty|Return].
{ exfalso;exact(trie_return_is_hit _ _ _ _ _ Hit Empty). }
assert(Nd:has_word entry(strlit "node")node)by(apply bind_other;[discriminate|exact N]).
assert(Length:eval entry(trie_node_read 168)=eval entry(Var Local(strlit "vl"))).
{ change(eval entry(trie_node_read 168)=Some(ValWord vl)).
rewrite <-Read;unfold trie_node_read,trie_node_address;cbn[eval Galette.HOL.src.list.src.list.extra.OPT_MMAP];rewrite Nd,N;reflexivity. }
pose proof(direct_trie_return _ _ _ _ Return)as Result.
destruct(evaluated_trie_value entry (trie_node_read 160)(Var Local(strlit "vl")) present ptr len Result)
as(_ & _ & ActualLength).
cbn[eval]in ActualLength;rewrite V in ActualLength;injection ActualLength as Eq.
apply(returned_trie_branch_value entry lo hi kinds live node present ptr len Values Live Kind Nd Length);
[congruence|exact Result].
Qed.

Local Lemma return_after_known_guard {F}(s t:state 64 F) g pat tail value:
eval s g=Some(ValWord(n2w 0)) ->
evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros G Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(if_zero g pat panLang.Skip s G),(evaluate_eqn panLang.Skip)in Run;exact Run.
Qed.

Local Lemma return_inside_known_guard {F}(s t:state 64 F) g pat tail value:
eval s g=Some(ValWord(n2w 1)) ->ends_path pat=true ->
evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
evaluate(pat,s)=(Some(panSem.Return value),t).
Proof.
intros G End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite G in Run.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(evaluate(pat,s))as[[ret|]u]eqn:E.
- injection Run as <- <-;reflexivity.
- exfalso;exact(ends_path_sound pat End s u E).
Qed.

Local Lemma extension_walk_never_returns_hit {F}(s t:state 64 F) present ptr len:
present<>n2w 0 ->
evaluate(trie_walk_extension_step,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
False.
Proof.
intros Hit Run;destruct(reaches_lexical_return trie_walk_extension_step s t _ eq_refl Run)
as(e & entry & At & _ & Read).
change(List.In e[trie_miss_result;trie_miss_result])in At.
destruct At as[<-|[<-|[]]];apply Hit;injection Read;intros;congruence.
Qed.

Local Lemma case_walk_node_live {F}(s:state 64 F) live nibs len w:
walk_cursor s live nibs len ->
eval s trie_walk_node_guard=Some(ValWord w) ->w<>n2w 0 ->
exists node,has_word s(strlit "node")node /\live node.
Proof.
intros (node & pos & Nd & Live & _) G On.
exists node;split;[exact Nd|].
destruct Live as[->|Ok];[|exact Ok].
rewrite(trie_walk_guard_word _ _ Nd)in G;injection G as <-;contradiction.
Qed.

Theorem returning_trie_walk_iteration {F}(s t:state 64 F) kinds live nibs nlen lo hi present ptr len w:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
walk_cursor s live nibs nlen ->
eval s trie_walk_node_guard=Some(ValWord w) ->w<>n2w 0 ->
evaluate(trie_walk_iteration,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Cur On Nonzero Run Hit.
destruct(case_walk_node_live s live nibs nlen w Cur On Nonzero)as(node & N & Live).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & final & Read & Rest & ->).
destruct(scalar_load_word _ _ _ Read)as(tag & ->).
pose proof(trie_walk_tag_from_graph s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in *.
assert(K:has_word checked(strlit "k")tag)by apply bind_same.
assert(Nd:has_word checked(strlit "node")node)by(apply bind_other;[discriminate|exact N]).
assert(Ck:code checked=guest_table)by exact C.
destruct(kinds node)eqn:Kind.
- change(tag=n2w 0)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest;
rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite Yes in Rest;
destruct(evaluate(pat,checked))as[[r|]u]eqn:Fail
end.
+ injection Rest as FailedCode _;subst r;exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Ck Fail I).
+ exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Ck Fail I).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 1)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);
pose proof(return_inside_known_guard checked final g pat q _ Yes eq_refl Rest)as Leaf
end.
exact(returning_trie_leaf_step checked final kinds live node lo hi present ptr len
Ck Values Live Kind Nd Leaf Hit).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);
pose proof(return_after_known_guard checked final g pat q _ No Rest)as Choose
end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exfalso;exact(extension_walk_never_returns_hit _ _ _ _ _ Hit Choose).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);
pose proof(return_after_known_guard checked final g pat q _ No Rest)as Choose
end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exact(returning_trie_branch_step checked final kinds live node lo hi present ptr len Values Live Kind Nd Choose Hit).
Qed.

Import FunctionalExtensionality.
Import Qz20de Qz913 Qz911 Qz535 Qz81 Qze1 Qzb3 Qz28f.

Local Lemma walk_reached_read_layout {F} p(s:state 64 F) q t:
reached p s q t ->memaddrs t=memaddrs s /\be t=be s.
Proof.
intro At;induction At as[|a u b v _ [D B] Step];[split;reflexivity|].
rewrite <-D,<-B;destruct Step;try solve[split;reflexivity];
match goal with Run:evaluate(_,?before)=(_,?after)|-_ =>
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _);exact(conj Dom End)
end.
Qed.

Local Lemma trie_walk_read_frame {F}(s t:state 64 F)p:
code s=guest_table ->reached trie_walk_body s p t ->
memory t=memory s /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros C At;split;[|exact(walk_reached_read_layout _ _ _ _ At)].
apply functional_extensionality;intro a;exact(trie_walk_reached_memory s t p C At a).
Qed.

Local Lemma lexical_no_continue {F} p : records_lexical_returns p=true ->
forall(at_entry t:state 64 F),evaluate(p,at_entry)<>(Some Continue,t).
Proof.
induction p;cbn[records_lexical_returns];intros Checked at_entry t Run;try discriminate Checked.
all:try solve[exact(while_no_continue _ _ _ _ Run)].
all:try solve[destruct o as[[[dst|][hook|]]|];try discriminate Checked;
exact(unhandled_no_continue None _ _ _ _ Run)].
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval at_entry e);[|discriminate Run];destruct(bool_decide _);[|discriminate Run].
destruct(evaluate(p,_))as[ret u]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval at_entry e)as[[[w]| |]|],(eval at_entry e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Checked as[A B];destruct(evaluate(p1,at_entry))as[[ret|]u]eqn:E.
+ injection Run as Code _;rewrite Code in E;exact(IHp1 A _ _ E).
+ exact(IHp2 B _ _ Run).
- apply Bool.andb_true_iff in Checked as[A B];destruct(eval at_entry e)as[[[w]| |]|];try discriminate Run.
destruct(negb _);[exact(IHp1 A _ _ Run)|exact(IHp2 B _ _ Run)].
- destruct(Galette.HOL.src.list.src.list.extra.OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
destruct(clock at_entry=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[ret|]u];[destruct ret|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
destruct(evaluate(p,_))as[result final]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(_<=?_)|];discriminate Run.
Qed.

Theorem returning_trie_walk_loop_interval {F}(start s t:state 64 F) kinds live nibs nlen lo hi present ptr len:
code start=guest_table ->holds(trie_graph_assertion kinds live)(memory start) ->
holds(witness_value_slices lo hi kinds live)(memory start) ->
nibble_prefix start nibs(w2n nlen) ->
reached trie_walk_body start trie_walk_loop s ->walk_cursor s live nibs nlen ->
evaluate(trie_walk_loop,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Key;revert s.
intro s;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel At Cur Run Hit.
rewrite trie_walk_loop_checked in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s trie_walk_node_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Active;[|discriminate Run].
assert(Nonzero:w<>n2w 0).
{ intro Z;apply Bool.negb_true_iff in Active;rewrite Z in Active;discriminate Active. }
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(NodeTest:eval(dec_clock s)trie_walk_node_guard=Some(ValWord w))by exact G.
assert(CurStep:walk_cursor(dec_clock s)live nibs nlen)by exact Cur.
assert(Cstep:code(dec_clock s)=guest_table)by exact(path_code _ _ C _ _ At).
destruct(trie_walk_read_frame start s trie_walk_loop C At)as(Mem & Domain & Endian).
assert(GraphStep:holds(trie_graph_assertion kinds live)(memory(dec_clock s))).
{ change(holds(trie_graph_assertion kinds live)(memory s));rewrite Mem;exact Graph. }
destruct(evaluate(trie_walk_iteration,dec_clock s))as[[ret|]u]eqn:Step.
- destruct ret;try discriminate Run.
+ exfalso;exact(lexical_no_continue trie_walk_iteration eq_refl (dec_clock s) u Step).
+ injection Run as GotValue _;rewrite GotValue in Step.
assert(ValStep:holds(witness_value_slices lo hi kinds live)(memory(dec_clock s))).
{ change(holds(witness_value_slices lo hi kinds live)(memory s));rewrite Mem;exact Values. }
exact(returning_trie_walk_iteration (dec_clock s) u kinds live nibs nlen lo hi present ptr len w
Cstep GraphStep ValStep CurStep NodeTest Nonzero Step Hit).
- assert(KeyStep:nibble_prefix(dec_clock s)nibs(w2n nlen)).
{ change(nibble_prefix s nibs(w2n nlen));unfold nibble_prefix,small_byte_at,loaded_byte in *.
rewrite Mem,Domain,Endian;exact Key. }
pose proof(normal_trie_walk_iteration (dec_clock s)u kinds live nibs nlen w Cstep GraphStep KeyStep
CurStep NodeTest Nonzero Step)as Next.
assert(NextAt:reached trie_walk_body start trie_walk_loop u).
{ rewrite trie_walk_loop_checked in *.
exact(reached_child _ _ _ _ _ _ At
(while_next_run _ _ s w None u G Nonzero Tick Step(or_introl eq_refl))). }
assert(Smaller:clock u<fuel).
{ pose proof(panSem.evaluate_clock _ _ _ _ Step)as Up.
change(clock u<=clock s-1)in Up;lia. }
apply(IH (clock u)Smaller u eq_refl NextAt Next);[rewrite trie_walk_loop_checked;exact Run|exact Hit].
Qed.

Theorem returned_witness_trie_interval {F}(s t:state 64 F) kinds live root nibs nlen lo hi present ptr len:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
live_child live root ->has_word s(strlit "node")root ->
has_word s(strlit "nibs")nibs ->has_word s(strlit "nlen")nlen ->
nibble_prefix s nibs(w2n nlen) ->
evaluate(trie_walk_body,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Root Node Nibs Len Key Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & final & [= <-] & Tail & ->).
set(entry:=set_var(strlit "pos")(ValWord(n2w 0))s)in *.
destruct(return_from_seq _ _ _ _ _ Tail)as[Loop|(empty_site & _ & Miss)].
2:{ exfalso;exact(trie_return_is_hit _ _ _ _ _ Hit Miss). }
assert(At:reached trie_walk_body s trie_walk_loop entry).
{ assert(Start:reached trie_walk_body s (Seq trie_walk_loop(panLang.Return trie_miss_result))entry).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) _).
apply dec_run;reflexivity. }
exact(reached_child _ _ _ _ _ _ Start(seq_left_run _ _ _)). }
assert(Cur:walk_cursor entry live nibs nlen).
{ exists root,(n2w 0);split;[apply bind_other;[discriminate|exact Node]|split;[exact Root|]].
split;[apply bind_same|split;[change(0<=w2n nlen);lia|]].
split;[apply bind_other;[discriminate|exact Nibs]|apply bind_other;[discriminate|exact Len]]. }
exact(returning_trie_walk_loop_interval s entry final kinds live nibs nlen lo hi present ptr len
C Graph Values Key At Cur Loop Hit).
Qed.
End Qz20df.

Module Qz20e0.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbd1 Qz20df Qz973 Qz930 Qz378 Qz3 Qz5 Qz1 Qz1c6 Qz8f Qz129 Qz914 Qz9d Qz913 Qzbd0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_trie_cells kinds live a:Prop:=
cells(trie_graph_assertion kinds live)a \/cells(witness_value_slices 0 0 kinds live)a.

Local Example lookup_key_encoder:
FLOOKUP guest_table(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example lookup_trie_walk:
FLOOKUP guest_table(strlit "trie_walk")=
Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],
(trie_walk_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_witness_trie_lookup {F}(s t:state 64 F) kinds live root key scratch lo hi present ptr len:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
live_child live root ->has_word s(strlit "root")root ->has_word s(strlit "key_hash32")key ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord scratch) ->
w2n scratch+64<=dimword 64 ->
(forall a,witness_trie_cells kinds live a -> w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a) ->
evaluate(function_body guestFn_trie_lookup,s)=(Some(panSem.Return(witness_leaf_value present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Live Root Key Buf Fits SeparatedRanges Run Hit.
lazymatch type of Run with evaluate(?p,_)=_ =>
let ast:=eval cbv[function_body guestFn_trie_lookup panLang.body]in p in
lazymatch ast with Seq ?head ?tail =>
destruct(returning_sequence head tail s t _ eq_refl Run)as(encoded & Encode & Walk)
end
end.
destruct(ordinary_call_exit _ _ _ _ _ Encode I)
as(args & body & ls & shape & val & u & Args & Lookup & Read & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key,Buf in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,lookup_key_encoder in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(encoder:=st) in * end.
assert(Room:w2n(n2w 32:word 64)+4<dimword 64)by(vm_compute;reflexivity).
change(w2n scratch+2*w2n(n2w 32:word 64)<=dimword 64)in Fits.
pose proof(key_to_nibbles_contents encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)as Nibbles.
destruct(nibble_output_range encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)
as(Globals & Keep).
change(unchanged_around_bytes encoder u (w2n scratch)64)in Keep.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
destruct(returned_tail_call _ _ _ _ _ Walk)
as(vs & body & refs & form & final & RArgs & RLook & RRun).
cbn[eval extra.OPT_MMAP set_locals locals globals]in RArgs;rewrite Globals in RArgs.
change(FLOOKUP(globals encoder)(strlit "mpt_nib_scratch")=Some(ValWord scratch))in Buf.
rewrite Root,Buf in RArgs;injection RArgs as <-.
unfold lookup_code in RLook;cbn[set_locals code]in RLook.
rewrite Cu,lookup_trie_walk in RLook;destruct(_ && _)%bool;[injection RLook as <- <- <-|discriminate RLook].
assert(Gu:holds(trie_graph_assertion kinds live)(memory u)).
{ eapply holds_local;[|exact Graph];intros a A;apply Keep,SeparatedRanges;left;exact A. }
assert(Vu:holds(witness_value_slices lo hi kinds live)(memory u)).
{ eapply holds_local;[|exact Values];intros a A;apply Keep,SeparatedRanges;right;exact A. }
lazymatch type of RRun with evaluate(_,?st)=_=>set(entry:=st) in * end.
exact(returned_witness_trie_interval entry final kinds live root scratch(n2w 64)lo hi present ptr len
Cu Gu Vu Live eq_refl eq_refl eq_refl Nibbles RRun Hit).
Qed.
End Qz20e0.

Module Qz20e1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbce Qzcfc Qz17c Qz81 Qz3 Qz5.

Local Opaque evaluate.
Local Transparent guest_table.
Local Example decoder_digest_closure:
forallb (fun k=>forallb (Qz17c.entry_ok k decode_child) (functions guestAst))
root_constants=true.
Proof. vm_compute;reflexivity. Qed.

Example decoder_digest_full:decode_child(strlit "rlp_decode_fully")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_slices:decode_child(strlit "rlp_list_to_slices")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_item:decode_child(strlit "rlp_item")=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.
Definition same_digest_globals {F}(s t:state 64 F):Prop:=
forall key,List.In key root_constants ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.

Lemma decoder_digest_callee {F}(s t:state 64 F) f (args:list(v 64)) p ls sh r:
decode_child f=true ->
lookup_code guest_table f args=Some(p,(ls,sh)) ->
code s=guest_table ->
evaluate(p,s)=(r,t) ->same_digest_globals s t.
Proof.
intros Allowed Look C Run key In.
pose proof((proj1(forallb_forall _ _))decoder_digest_closure key In)as Closed.
assert(Callee:forall table,table=guest_table ->lookup_code table f args=Some(p,(ls,sh)) ->
keeps_key key decode_child p=true).
{ intros table Table Entry;unfold lookup_code in Entry.
destruct(FLOOKUP table f)as[[xs [b rt]]|]eqn:Found;[|discriminate].
destruct(_&&_)%bool in Entry;[injection Entry as <- _ _|discriminate].
rewrite Table in Found.
exact(lookup_guest_entry key decode_child f xs b rt Closed Found Allowed). }
exact(run_keeps_key key decode_child Closed (p,s) C(Callee guest_table eq_refl Look) r t Run).
Qed.
End Qz20e1.

Module Qz20e2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz6c Qz6b Qzc16 Qzc11 Qz69 Qz374 Qz9f Qz90 Qz19b Qz9a Qzbce Qzab Qz63 Qz4f Qz18 Qz5 Qz3 Qz4d Qz67 Qz1 Qz40 Qz8f Qz70 Qz42 Qz20e1.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Lemma after_mpt_guard {F} g args tail(s t:state 64 F)out:
code s=guest_table ->
evaluate(Seq(If g (Call(Some(None,None))(strlit "mpt_fail")args) Skip)tail,s)=
(Some(panSem.Return out),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|tag fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn Skip)in E;exact(conj eq_refl E).
- destruct(evaluate(Call _ _ _,s))as[[r|]last]eqn:Bad.
+ injection E as -> _;exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C Bad Logic.I).
+ exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C Bad Logic.I).
Qed.

Definition decoded_account_fields:prog 64:=
match account_tail with
| Seq _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ fields)))=>fields
| _=>Skip
end.
Local Example slices_entry:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem decoded_account_descriptors {F}(s t:state 64 F) hp fp sp ptr rem dst lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->has_word s(strlit "acct_out")dst ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->
exists (en last:state 64 F) next,
mapped en /\arena_pointers en next fp sp /\ordered_arenas next fp sp /\
w2n hp+64<=w2n next /\
has_word en(strlit "arr")hp /\has_word en(strlit "acct_out")dst /\
bounded_descriptors en hp 4 lo hi /\same_digest_globals s en /\
evaluate(decoded_account_fields,en)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord P N D Low Fit Bound Run.
unfold decoder_body,function_body in Run;cbn [guestFn_decode_account_from_leaf body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & z & _ & Err & ->).
lazymatch type of Err with evaluate(_,?x)=_=>set(start:=x)in * end.
destruct(after_caught_rlp_code 20 (strlit "it")(strlit "rlp_decode_fully")
[Var Local(strlit "p");Var Local(strlit "n")] account_tail start z out (proj1 Map) Err)
as(args & pc & ls & sh & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
pose proof(decoder_digest_callee parsed_entry parsed (strlit "rlp_decode_fully") _ _ _ _ _
decoder_digest_full Look (proj1 Map) Parse)as FixedAtParse.
assert(Was:Qz90.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(full_framed _ _ _ _ Look s parsed_entry parsed hp fp sp value Was Parse)as(Mp & _ & Hp & _).
destruct(full_slice_endpoint ptr rem value (guest_full_slice ptr rem pc ls sh (dec_clock start) parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))as(tag & data & size & -> & Lower & End).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord size;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(after_mpt_guard _ _ _ before z out (proj1 Mp) Tail)as(_ & ToSlices).
destruct(returned_bind_state _ _ _ _ _ _ _ _ ToSlices)
as(vs & b & l & rt & rv & sliced & q & A & Lookup & Slice & Next & ->).
cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as <-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
assert(LookupSlice:lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord size]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size),Comb[One;One]))).
{ unfold lookup_code;rewrite slices_entry.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end. }
rewrite LookupSlice in Lookup;injection Lookup as <- <- <-.
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in * end.
pose proof(decoder_digest_callee entry sliced (strlit "rlp_list_to_slices") _ _ _ _ _
decoder_digest_slices LookupSlice (proj1 Mp) Slice)as FixedAtSlice.
assert(Ptr:has_word entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(returned_slice_descriptors entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len ltac:(lia) Slice)
as(count & -> & Descs).
destruct(bounded_slices_frame entry sliced hp fp sp _ Mp Hp Ord Slice)
as(other & Eq & _ & Frame).
injection Eq as <-.
set(after:=set_var(strlit "sl")(panSem.RStruct[ValWord hp;ValWord count])(set_locals(locals before)sliced))
in Next.
pose proof(mapped_preserved _ _ _ _ Slice Mp)as(Mc & Md).
destruct(after_mpt_guard _ _ _ after q out Mc Next)as(Four & Local).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span & Ptr' & Ord' & _ & _).
destruct(returned_decl _ _ _ _ _ _ _ Local)as(arr & finish & V & Fields & ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as <-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(A:has_word en(strlit "arr")hp)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Dst:has_word en(strlit "acct_out")dst)
by(unfold en,after,before,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
exists en,finish,(heap_next hp(n2w(4*16)));split;[exact(conj Mc Md)|split;
[exact Ptr'|split;[exact Ord'|split;[exact Span|split;[exact A|split;[exact Dst|split;[|split;[|exact(conj Fields eq_refl)]]]]]]]].
- intros j In;destruct(Descs j In)as(p & n & Cell & At & Nz & Fits).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros key In.
exact(eq_trans(FixedAtSlice key In)(FixedAtParse key In)).
Qed.
End Qz20e2.

Module Qz20e3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20e2 Qzc11 Qz69 Qz90 Qz8f Qz70 Qz1 Qz18 Qz42 Qz4a Qz67 Qz5 Qz3 Qz63 Qzbce Qz20e1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation arr_key:=(strlit "arr").
Local Abbreviation out_key:=(strlit "acct_out").

Definition account_item_binding (name:mlstring) i tail:prog 64:=
DecCall name (Comb[One;One;One;One])(strlit "rlp_item")(item_descriptor_args arr_key i)tail.
Definition after_storage_field_decode:prog 64:=
match decoded_account_fields with DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ p))=>p
| _=>Skip end.
Definition after_account_field_decode:prog 64:=
match after_storage_field_decode with DecCall _ _ _ _ p=>p|_=>Skip end.
Local Example account_code_hash_field:
after_storage_field_decode=account_item_binding(strlit "f3")3 after_account_field_decode.
Proof. reflexivity. Qed.
Local Example account_first_fields:
decoded_account_fields=account_item_binding(strlit "f0")0
(account_item_binding(strlit "f1")1(account_item_binding(strlit "f2")2 after_storage_field_decode)).
Proof. reflexivity. Qed.

Local Lemma descriptor_frame_below {F}(s t:state 64 F) arr count lo hi fence:
unchanged_below s t fence ->w2n arr+16*count<=fence ->fence<dimword 64 ->
bounded_descriptors s arr count lo hi ->bounded_descriptors t arr count lo hi.
Proof.
intros(_ & _ & Keep) Bound Room Rows j J;destruct(Rows j J)as(p & n & Cells & Fit).
exists p,n;split;[|exact Fit];unfold descriptor in *.
rewrite !Keep;[exact Cells| |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by lia;lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by lia;lia.
Qed.

Local Lemma returning_account_item_binding {F}(s t:state 64 F) name index tail hp fp sp arr dst lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s arr_key arr ->has_word s out_key dst ->
name<>arr_key ->name<>out_key ->index<4 ->
w2n arr+64<=w2n hp ->hi<dimword 64 ->bounded_descriptors s arr 4 lo hi ->
evaluate(account_item_binding name index tail,s)=(Some(panSem.Return out),t) ->
exists (entry last:state 64 F) tag ptr size total,
has_word entry arr_key arr /\has_word entry out_key dst /\mapped entry /\
arena_pointers entry hp fp sp /\bounded_descriptors entry arr 4 lo hi /\
FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) /\
lo<=w2n ptr /\w2n ptr+w2n size<=hi /\same_digest_globals s entry /\
(forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\
evaluate(tail,entry)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord A D AN DN Index Span Ceiling Rows Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & mid & last & Args & Look & Exec & Next & ->).
destruct(returned_item_from_descriptor s mid arr_key arr index 4 lo hi vs b ls sh v
Map A Rows Index Ceiling Args Look Exec)as(tag & ptr & size & total & Result & Min & Max).
rewrite(proj1 Map)in Look.
set(en:=set_locals ls(dec_clock s))in Exec.
pose proof(decoder_digest_callee en mid (strlit "rlp_item") _ _ _ _ _
decoder_digest_item Look (proj1 Map) Exec)as Fixed.
assert(Pre:Qz90.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(item_framed _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M & _ & P & Below & _).
set(entry:=set_var name v(set_locals(locals s)mid))in *.
assert(Ar:has_word entry arr_key arr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=arr_key));congruence).
assert(Dst:has_word entry out_key dst)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=out_key));congruence).
assert(Value:FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]))
by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction]).
assert(Keep:bounded_descriptors entry arr 4 lo hi).
{ apply(descriptor_frame_below s entry arr 4 lo hi (w2n fp));[exact Below| |apply w2n_lt|exact Rows].
destruct Ord as(_ & Up & Low & _);lia. }
exists entry,last,tag,ptr,size,total;split;[exact Ar|split;[exact Dst|split;[exact M|split;[exact P|
split;[exact Keep|split;[exact Value|split;[exact Min|split;[exact Max|split;[exact Fixed|split;[|exact(conj Next eq_refl)]]]]]]]]]].
intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
Qed.

Theorem returned_account_storage_payload {F}(s t:state 64 F) hp fp sp ptr rem dst lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->has_word s out_key dst ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->
exists (entry fin:state 64 F) tag root size total ct code_ptr code_size code_total,
mapped entry /\has_word entry out_key dst /\
FLOOKUP(locals entry)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) /\
FLOOKUP(locals entry)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord code_ptr;ValWord code_size;ValWord code_total]) /\
lo<=w2n root /\w2n root+w2n size<=hi /\same_digest_globals s entry /\
evaluate(after_account_field_decode,entry)=(Some(panSem.Return out),fin) /\memory t=memory fin.
Proof.
intros M Arena Order P N D Low Fit Bound Run.
destruct(decoded_account_descriptors s t hp fp sp ptr rem dst lo hi out M Arena Order P N D Low Fit Bound Run)
as(en & last & next & Me & Pe & Oe & Span & Arr & Dst & Rows & Fixed & Body & End).
assert(Ceiling:hi<dimword 64)by(pose proof(w2n_lt hp);lia).
rewrite account_first_fields in Body.
destruct(returning_account_item_binding en last (strlit "f0")0 _ next fp sp hp dst lo hi out
Me Pe Oe Arr Dst ltac:(discriminate) ltac:(discriminate) ltac:(lia) Span Ceiling Rows Body)
as(u & z & _ & _ & _ & _ & Au & Du & Mu & Pu & Ru & _ & _ & _ & Fixed0 & _ & V & E).
destruct(returning_account_item_binding u z (strlit "f1")1 _ next fp sp hp dst lo hi out
Mu Pu Oe Au Du ltac:(discriminate) ltac:(discriminate) ltac:(lia) Span Ceiling Ru V)
as(x & y & _ & _ & _ & _ & Ax & Dx & Mx & Px & Rx & _ & _ & _ & Fixed1 & _ & W & J).
destruct(returning_account_item_binding x y (strlit "f2")2 _ next fp sp hp dst lo hi out
Mx Px Oe Ax Dx ltac:(discriminate) ltac:(discriminate) ltac:(lia) Span Ceiling Rx W)
as(k & p & tag & root & size & total & Ak & Dk & Mk & Pk & Rk & Field & Min & Max & Fixed2 & _ & Continue & Km).
rewrite account_code_hash_field in Continue.
destruct(returning_account_item_binding k p (strlit "f3")3 _ next fp sp hp dst lo hi out
Mk Pk Oe Ak Dk ltac:(discriminate) ltac:(discriminate) ltac:(lia) Span Ceiling Rk Continue)
as(entry & fin & ct & payload & len & bytes & _ & A & Map & _ & _ & Code & _ & _ & Fixed3 & Other & Return & Done).
exists entry,fin,tag,root,size,total,ct,payload,len,bytes;split;[exact Map|split;[exact A|split;[
rewrite Other by discriminate;exact Field|split;[exact Code|split;[exact Min|split;[exact Max|
split;[|split;[exact Return|congruence]]]]]]]].
intros key In.
exact(eq_trans(Fixed3 key In)(eq_trans(Fixed2 key In)
(eq_trans(Fixed1 key In)(eq_trans(Fixed0 key In)(Fixed key In))))).
Qed.
End Qz20e3.

Module Qz20e4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzbce Qzbcf Qz94 Qz9a Qz50 Qz51 Qzd4 Qz1c Qz1 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition optional_account_digest off field absent fail:prog 64:=
let bytes:=RField 2(Var Local field) in
If (Cmp Equal bytes(Const(n2w 0)))
(Store(account_field off)(Var Global absent))
(Seq(If(Cmp NotEqual bytes(Const(n2w 32)))
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)]) Skip)
(Store(account_field off)(RField 1(Var Local field)))).

Lemma optional_account_digest_write {F}(s t:state 64 F) off field absent fail dst tag ptr size total default:
code s=guest_table ->
has_word s account_output_key dst ->
FLOOKUP(locals s)field=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) ->
FLOOKUP(globals s)absent=Some(ValWord default) ->
evaluate(optional_account_digest off field absent fail,s)=(None,t) ->
exists key,
(key=default /\size=n2w 0 \/key=ptr /\size=n2w 32) /\gas_cell t dst off=panSem.Word key /\
globals t=globals s /\locals t=locals s /\
forall a,a<>(dst+n2w off)%w ->memory t a=memory s a.
Proof.
intros C D Field Absent Run.
assert(E:forall e key,eval s e=Some(ValWord key) ->
evaluate(Store(account_field off)e,s)=(None,t) ->
gas_cell t dst off=panSem.Word key /\globals t=globals s /\locals t=locals s /\
forall a,a<>(dst+n2w off)%w ->memory t a=memory s a).
{ intros e key V StoreRun.
destruct(stored_word _ _ _ _ _ _ (account_field_eval s dst off D) V StoreRun)as(_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ StoreRun)as(L & G).
exact(conj Cell(conj G(conj L Other))). }
unfold optional_account_digest in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Field in Run.
change((if negb(bool_decide((if bool_decide(size=n2w 0) then n2w 1 else n2w 0)=n2w 0:>word 64))
then evaluate(Store(account_field off)(Var Global absent),s)
else evaluate(Seq(If(Cmp NotEqual(RField 2(Var Local field))(Const(n2w 32)))
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)]) Skip)
(Store(account_field off)(RField 1(Var Local field))),s))=(None,t))in Run.
destruct(bool_decide(size=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
exists default;split;[left;auto|exact(E (Var Global absent) default Absent Run)].
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
destruct(seq_done _ _ _ _ Run)as(u & Guard & StoreRun).
pose proof(mpt_fail_guard _ _ _ _ C Guard)as Same;subst u.
assert(Size:size=n2w 32).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Field in Guard.
destruct(bool_decide(size=n2w 32))eqn:X;[apply bool_decide_spec in X;exact X|exfalso].
change((if negb(bool_decide((if negb(bool_decide(size=n2w 32))then n2w 1 else n2w 0)=n2w 0:>word 64))
then evaluate(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)],s)
else evaluate(Skip,s))=(None,s))in Guard.
rewrite X in Guard;cbn[negb]in Guard.
exact(mpt_fail_cannot_finish _ _ _ _ C Guard Logic.I). }
exists ptr;split;[right;auto|].
apply(E(RField 1(Var Local field)));[cbn[eval];rewrite Field;reflexivity|exact StoreRun].
Qed.
End Qz20e4.

Module Qz20e5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20e3 Qz20e4 Qzcfc Qzbce Qz17c Qzd7f Qze0 Qz54 Qz1c6 Qzd4 Qz4a Qz18 Qz81 Qze1 Qz1 Qz4f7 Qz3 Qz5 Qz68 Qz20e1 Qz63.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Definition root_digest_tail:prog 64:=
Seq(optional_account_digest 40(strlit "f2")(strlit "empty_trie_root")23)
(Seq(optional_account_digest 48(strlit "f3")(strlit "empty_code_hash")24)
(panLang.Return(Const(n2w 0)))).
Definition storage_root_write_site(p:prog 64):bool:=
match p with
| Seq(If(Cmp Equal(RField 2(Var Local key))(Const w))_ _) _=>
bool_decide(key=strlit "f2")&&bool_decide(w=n2w 0)
| _=>false
end.
Definition account_digest_keys:=map strlit["acct_out";"f2";"f3"].
Local Example root_digest_path:
prefix_target storage_root_write_site account_digest_keys after_account_field_decode=Some root_digest_tail.
Proof. vm_compute;reflexivity. Qed.

Definition digest_tail_calls f:=bool_decide(f=strlit "mpt_fail" \/f=strlit "memzero").
Local Example digest_tail_constants:
forallb(fun k=>forallb(Qz17c.entry_ok k digest_tail_calls)(functions guestAst) &&
keeps_key k digest_tail_calls after_account_field_decode)root_constants=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem decoded_root_cell {F}(s t:state 64 F) dst tag root size total ct ptr len bytes empty code_empty out:
code s=guest_table ->has_word s account_output_key dst ->
FLOOKUP(locals s)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) ->
FLOOKUP(locals s)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]) ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->
evaluate(after_account_field_decode,s)=(Some(panSem.Return out),t) ->
exists key,gas_cell t dst 40=panSem.Word key /\(key=empty \/key=root /\size=n2w 32).
Proof.
intros C D F2 F3 Root Code Run.
destruct(checked_prefix_path _ _ _ _ root_digest_path _ _ _ _ _ (reached_root after_account_field_decode s) Run)
as(u & last & Path & At & Slots & Tail).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(exit & Whole & Same).
rewrite Run in Whole;injection Whole as <-.
pose proof(f_equal (@memory _ _) Same:memory t=memory last)as Mem.
assert(Keep:forall k,List.In k root_constants ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In.
pose proof((proj1(forallb_forall _ _))digest_tail_constants k In)as Q.
apply Bool.andb_true_iff in Q as(Closed & Rule).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Rule At)). }
assert(Ru:FLOOKUP(globals u)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite Keep;[exact Root|cbn;auto]).
assert(Cu:FLOOKUP(globals u)(strlit "empty_code_hash")=Some(ValWord code_empty))by(rewrite Keep;[exact Code|cbn;auto]).
assert(Du:has_word u account_output_key dst)by(unfold has_word;rewrite Slots;[exact D|cbn;auto]).
assert(A:FLOOKUP(locals u)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]))
by(rewrite Slots;[exact F2|cbn;auto]).
assert(B:FLOOKUP(locals u)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]))
by(rewrite Slots;[exact F3|cbn;auto]).
unfold root_digest_tail in Tail.
destruct(returning_sequence (optional_account_digest 40(strlit "f2")(strlit "empty_trie_root")23) _ _ _ _ eq_refl Tail)as(x & SetRoot & Rest).
destruct(returning_sequence (optional_account_digest 48(strlit "f3")(strlit "empty_code_hash")24) _ _ _ _ eq_refl Rest)as(y & SetCode & Return).
pose proof(path_code _ _ C _ _ At)as CodeU.
destruct(optional_account_digest_write u x 40 (strlit "f2")(strlit "empty_trie_root")23 dst tag root size total empty
CodeU Du A Ru SetRoot)as(key & Choice & Value & G & L & _).
assert(CodeX:code x=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ SetRoot)CodeU).
assert(Dx:has_word x account_output_key dst)by(unfold has_word;now rewrite L).
destruct(optional_account_digest_write x y 48 (strlit "f3")(strlit "empty_code_hash")24 dst ct ptr len bytes code_empty
CodeX Dx ltac:(now rewrite L) ltac:(now rewrite G) SetCode)as(_ & _ & _ & _ & _ & Frame).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last=memory y)as Kept.
exists key;split.
- unfold gas_cell in *;rewrite Mem,Kept,Frame;[exact Value|].
intro Eq;apply (proj1(offset_equal dst 40 48 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)))in Eq;discriminate.
- destruct Choice as[(-> & _)|(Eq & Sz)];[left;reflexivity|right;exact(conj Eq Sz)].
Qed.

Theorem returned_decoder_root_cell {F}(s t:state 64 F) hp fp sp ptr rem dst lo hi empty code_empty out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->has_word s account_output_key dst ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->
evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->
exists key,gas_cell t dst 40=panSem.Word key /\(key=empty \/lo<=w2n key /\w2n key+32<=hi).
Proof.
intros M Arena Ordered P N D Low Fit Bound Empty CodeEmpty Run.
destruct(returned_account_storage_payload s t hp fp sp ptr rem dst lo hi out
M Arena Ordered P N D Low Fit Bound Run)
as(entry & last & tag & root & size & total & ct & payload & len & bytes &
Map & Dst & F2 & F3 & Min & Max & Fixed & Tail & Mem).
assert(A:FLOOKUP(globals entry)(strlit "empty_trie_root")=Some(ValWord empty))
by(rewrite Fixed;[exact Empty|cbn;auto]).
assert(B:FLOOKUP(globals entry)(strlit "empty_code_hash")=Some(ValWord code_empty))
by(rewrite Fixed;[exact CodeEmpty|cbn;auto]).
destruct(decoded_root_cell entry last dst tag root size total ct payload len bytes empty code_empty out
(proj1 Map) Dst F2 F3 A B Tail)as(key & Cell & Choice).
exists key;split.
- unfold gas_cell;rewrite Mem;exact Cell.
- destruct Choice as[IsEmpty|(-> & Sz)];[left;exact IsEmpty|right].
rewrite Sz in Max;change(w2n(n2w 32:word 64))with 32 in Max.
exact(conj Min Max).
Qed.
End Qz20e5.

Module Qz20e6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzbcb Qzbd0 Qz20e5 Qzcfc Qz4f7 Qz17c Qz61c Qz54 Qz18 Qz63 Qz4f Qzd4 Qz3 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition witness_leaf_keys:=root_constants++map strlit["frame_mem_ptr";"scratch_ptr"].
Definition optional_lookup_callees:=
Eval vm_compute in grow_preparation 18 [strlit "ws_get_account_optional"].
Definition optional_lookup_member f:=existsb(fun k=>bool_decide(f=k))optional_lookup_callees.
Definition leaf_lookup_callees:=
Eval vm_compute in grow_preparation 16 [strlit "ws_account_leaf"].
Definition leaf_lookup_member f:=existsb(fun k=>bool_decide(f=k))leaf_lookup_callees.
Local Example leaf_keeps_keys:
forallb(fun k=>forallb(Qz17c.entry_ok k leaf_lookup_member)(functions guestAst) &&
keeps_key k leaf_lookup_member leaf_heap_body)witness_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example optional_keeps_roots:
forallb(fun k=>forallb(Qz17c.entry_ok k optional_lookup_member)(functions guestAst) &&
keeps_key k optional_lookup_member optional_account_body)root_constants=true.
Proof. vm_compute;reflexivity. Qed.

Definition witness_leaf_interval {F}(s:state 64 F)lo hi:Prop:=
forall en out present ptr len,
state_frame en=state_frame s ->
evaluate(leaf_heap_body,en)=(Some(panSem.Return(witness_leaf_value present ptr len)),out) ->
present<>n2w 0 ->lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Theorem returned_root_from_witness_interval {F}(s t:state 64 F) hp fp sp lo hi empty code_hash out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->hi<=w2n hp ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
witness_leaf_interval s lo hi ->
evaluate(storage_root_body,s)=(Some(panSem.Return out),t) ->
exists root,out=ValWord root /\(root=empty \/lo<=w2n root /\w2n root+32<=hi).
Proof.
intros M Arena Ordered Limit Empty CodeHash Span Run;pose proof(proj1 M)as C.
destruct(returned_storage_root_from_account s t out C Run)
as(opt & optdone & account & OptFrame & OptRun & _ & Choice).
pose proof(f_equal (@code _ _) OptFrame:code opt=code s)as Oc.
pose proof(f_equal (@globals _ _) OptFrame:globals opt=globals s)as Og.
assert(Co:code opt=guest_table)by congruence.
destruct Choice as[(_ & NoAccount)| (HasAccount & root & -> & Cell)].
- pose proof((proj1(forallb_forall _ _))optional_keeps_roots(strlit "empty_trie_root")
(or_introl eq_refl))as Q.
apply Bool.andb_true_iff in Q as(Closed & Rule).
pose proof(run_keeps_key _ _ Closed (optional_account_body,opt) Co Rule _ _ OptRun)as G.
change(FLOOKUP(globals optdone)(strlit "empty_trie_root")=FLOOKUP(globals opt)(strlit "empty_trie_root"))in G.
rewrite Og,Empty in G;rewrite G in NoAccount;injection NoAccount as <-.
exists empty;exact(conj eq_refl(or_introl eq_refl)).
- destruct(returned_optional_account_uses_leaf opt optdone (ValWord account) Co OptRun)
as(leaf & leafdone & present & ptr & len & Start & LeafRun & [(_ & E & _)|(Present & cut & last & Leaf & Cut & Call & CutMem)]).
{ injection E as E;contradiction. }
assert(Frame:state_frame leaf=state_frame s)by exact(eq_trans Start OptFrame).
pose proof(f_equal (@code _ _) Frame:code leaf=code s)as Lc.
pose proof(f_equal (@globals _ _) Frame:globals leaf=globals s)as Lg.
pose proof(f_equal (@memaddrs _ _) Frame:memaddrs leaf=memaddrs s)as Ld.
pose proof(f_equal (@globals _ _) Cut:globals cut=globals leafdone)as CutG.
pose proof(f_equal (@memaddrs _ _) Cut:memaddrs cut=memaddrs leafdone)as CutD.
pose proof(f_equal (@code _ _) Cut:code cut=code leafdone)as CutC.
assert(Cl:code leaf=guest_table)by congruence.
assert(Cu:code cut=guest_table)
by exact(eq_trans CutC(eq_trans(evaluate_code_invariant _ _ _ _ LeafRun)Cl)).
destruct(returning_decode_bound_leaf cut last present ptr len (ValWord account) Cu Leaf Call)
as(dec & fin & dst & value & Addr & Heap & G & _ & DecC & Domain & Room & Cap & P & N & Dst & Decode & End).
injection Addr as <-.
destruct(Span leaf leafdone present ptr len Frame LeafRun Present)as(Low & Fit).
assert(Keys:forall k,List.In k witness_leaf_keys ->FLOOKUP(globals cut)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))leaf_keeps_keys k In)as Q.
apply Bool.andb_true_iff in Q as(Closed & Rule).
rewrite CutG,<-Lg.
exact(run_keeps_key _ _ Closed (leaf_heap_body,leaf) Cl Rule _ _ LeafRun). }
assert(Hp:FLOOKUP(globals cut)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite CutG.
exact(account_leaf_restores_heap leaf leafdone hp _ Cl
ltac:(rewrite Lg;exact(proj1 Arena))LeafRun). }
rewrite Hp in Heap;injection Heap as <-.
assert(Fp:FLOOKUP(globals cut)(strlit "frame_mem_ptr")=Some(ValWord fp))
by(rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto));exact(proj1(proj2 Arena))).
assert(Sp:FLOOKUP(globals cut)(strlit "scratch_ptr")=Some(ValWord sp))
by(rewrite(Keys(strlit "scratch_ptr")ltac:(cbn;auto));exact(proj2(proj2 Arena))).
set(next:=heap_next hp(n2w 56))in *.
assert(Dir:arena_pointers dec next fp sp)
by(unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;exact(conj eq_refl(conj Fp Sp))).
assert(Next:ordered_arenas next fp sp).
{ destruct Ordered as(At & Top & Bottom & Ord & EndSp & Ah & Af & As).
specialize(Room Top);change(w2n heap_limit)with scratchStart in Cap.
unfold ordered_arenas;repeat split;try assumption;try lia;unfold next,heap_next;apply aligned_align. }
assert(Within:hi<=w2n next).
{ specialize(Room(proj1(proj2 Ordered)));lia. }
assert(MapDec:mapped dec).
{ split;[exact DecC|];rewrite Domain,CutD,(proj1(evaluate_invariants _ _ _ _ LeafRun)),Ld;exact(proj2 M). }
assert(E:FLOOKUP(globals dec)(strlit "empty_trie_root")=Some(ValWord empty))
by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact Empty).
assert(H:FLOOKUP(globals dec)(strlit "empty_code_hash")=Some(ValWord code_hash))
by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact CodeHash).
destruct(returned_decoder_root_cell dec fin next fp sp ptr len hp lo hi empty code_hash value
MapDec Dir Next P N Dst Low Fit Within E H Decode)as(key & Word & Range).
unfold gas_cell in Cell,Word;rewrite CutMem,End,Word in Cell;injection Cell as <-.
exists key;exact(conj eq_refl Range).
Qed.
End Qz20e6.

Module Qz20e7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20e0 Qzbd1 Qz378 Qz973 Qz930 Qz81 Qze1 Qze0 Qz54 Qz4f7 Qzbd0 Qz20e6 Qz5 Qz3 Qz1 Qz1c6 Qz8f Qz313 Qz1c5 Qzef Qze7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition account_lookup_root:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]).
Definition account_lookup_arguments:=[account_lookup_root;Var Local(strlit "h")].
Definition account_lookup_site:prog 64:=DecCall(strlit "r")(Comb[One;One;One])
(strlit "trie_lookup")account_lookup_arguments leaf_release_tail.
Definition account_lookup_mark(p:prog 64):bool:=
match p with DecCall _ _ name _ _=>bool_decide(name=strlit "trie_lookup")|_=>false end.

Local Example account_lookup_path:
prefix_target account_lookup_mark [] leaf_heap_body=Some account_lookup_site.
Proof. vm_compute;reflexivity. Qed.

Local Example account_lookup_decl:
FLOOKUP guest_table(strlit "trie_lookup")=
Some([(strlit "root",One);(strlit "key_hash32",One)],
(function_body guestFn_trie_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_account_leaf_lookup {F}(s t:state 64 F) out:
code s=guest_table ->
evaluate(leaf_heap_body,s)=(Some(panSem.Return out),t) ->
exists caller entry final ws root key,
reached leaf_heap_body s account_lookup_site caller /\
FLOOKUP(globals caller)(strlit "ws")=Some(ValWord ws) /\
memory caller(ws+n2w 24)%w=panSem.Word root /\
code entry=guest_table /\
reached leaf_heap_body s (function_body guestFn_trie_lookup) entry /\
has_word entry(strlit "root")root /\has_word entry(strlit "key_hash32")key /\
evaluate(function_body guestFn_trie_lookup,entry)=(Some(panSem.Return out),final) /\
caller_path account_lookup_mark account_lookup_site caller leaf_heap_body s /\
state_frame entry=state_frame caller.
Proof.
intros C Run.
destruct(checked_prefix_path _ _ _ _ account_lookup_path _ _ _ _ _ (reached_root _ s) Run)
as(caller & last & Path & Site & _ & Eval).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Eval)
as(vs & body & ls & shape & val & z & ret & Args & Lookup & At & Read & _ & Tail).
change(extra.OPT_MMAP(eval caller)account_lookup_arguments=Some vs)in Args.
cbn[account_lookup_arguments extra.OPT_MMAP]in Args.
destruct(eval caller account_lookup_root)as[root_value|]eqn:R;[|discriminate Args].
destruct(eval caller(Var Local(strlit "h")))as[key_value|]in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ R)as(root & ->);injection Args as <-.
rewrite(path_code _ _ C _ _ Site)in Lookup.
unfold lookup_code in Lookup;rewrite account_lookup_decl in Lookup.
destruct(_ && _)%bool eqn:Shapes in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Shapes as[_ Shapes];apply bool_decide_spec in Shapes.
assert(KeyShape:shape_of key_value=One).
{ inversion Shapes as[|a b xs ys _ Good];subst.
inversion Good as[|c d cs ds K _];symmetry;exact K. }
destruct(shaped_one key_value KeyShape)as(key & ->).
destruct(loaded_value_address _ _ _ R)as(address & A & _ & Root).
cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(globals caller)(strlit "ws"))as[[[ws]| |]|]eqn:Ws in A;try discriminate A.
change(Some(ValWord(ws+(n2w 24+n2w 0))%w)=Some(ValWord address))in A.
rewrite(proj1 WORD_ADD_0)in A;injection A as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(exit_entry:=st) in * end.
unfold leaf_release_tail in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>
destruct(returning_sequence p q exit_entry ret out eq_refl Tail)as(released & Release & End)end.
destruct(ordinary_call_exit _ _ _ _ _ Release I)as(_ & _ & _ & _ & _ & last_release & _ & _ & _ & _ & ->).
unfold loc in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End.
assert(Binding:FLOOKUP(locals exit_entry)(strlit "r")=Some val)
by(unfold exit_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[set_locals locals]in End;rewrite Binding in End.
destruct(_<=?_)in End;[injection End as Value _;subst val|discriminate End].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st) in * end.
exists caller,entry,z,ws,root,key;repeat split;try assumption;try reflexivity.
exact(path_code _ _ C _ _ At).
Qed.
End Qz20e7.

Module Qz20e8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz20db Qz20e7 Qz4f7 Qzc3d Qz20e0 Qz973 Qz930 Qzbd1 Qz378 Qzc1b Qzc1c Qzaff Qz425 Qzfc Qz2e9 Qz54 Qz20e6 Qzbcb Qz63 Qz41a Qz44f Qz3ab Qz18 Qz5 Qz3 Qz159 Qz4a Qz4f.

Open Scope N_scope.

Local Example account_leaf_uses_hash_prefix:
before_mark account_lookup_mark leaf_heap_body=account_leaf_prefix.
Proof. reflexivity. Qed.

Local Lemma witness_cells_above_prefix (bound:word 64) floor kinds live:
trie_blocks(w2n bound)live kinds ->witness_range_separated 0 floor kinds live ->
forall a,witness_trie_cells kinds live a ->floor<=w2n a.
Proof.
intros Layout Sep.
assert(Above:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|Good];[|exact Good].
destruct(kinds node);cbn[trie_block_bytes]in Bad;lia. }
assert(Offset:forall node off,live node ->off+8<=trie_block_bytes(kinds node) ->
floor<=w2n(node+n2w off)%w).
{ intros node off In Fit;pose proof(Above node In);pose proof(proj1 Layout node In).
rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. }
intros a [Shape|Value].
- change(structural_cell kinds live a)in Shape.
destruct Shape as(node & In & [->|Other]);[exact(Above node In)|].
destruct(kinds node)eqn:Kind in Other;try contradiction.
+ subst a;apply Offset;[exact In|now rewrite Kind].
+ destruct Other as(i & Small & ->);unfold slot_address.
apply Offset;[exact In|rewrite Kind;cbn[trie_block_bytes];lia].
- change(trie_value_cells kinds live a)in Value.
destruct Value as(node & off & In & At & [->| ->]);
apply Offset;[exact In| |exact In|];
destruct(kinds node);cbn[trie_value_offset trie_block_bytes]in *;try discriminate At;
injection At as <-;lia.
Qed.

Theorem published_account_leaf_interval {F}(s:state 64 F) hp ws nib lo hi:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->w2n sponge_frontier<=w2n ws ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
witness_leaf_interval s lo hi.
Proof.
intros M Heap Limit Scratch Forest WsLow Nib NibLow en out present ptr len Frame Run Hit.
pose proof(f_equal (@memory _ _) Frame:memory en=memory s)as MemEn.
pose proof(f_equal (@globals _ _) Frame:globals en=globals s)as GlobEn.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
destruct(returned_account_leaf_lookup en out _ (proj1 Me) Run)
as(caller & entry & final & found_ws & root & key & At & Found & AtRoot & Code & Visit & R & K &
Lookup & Prefix & EntryFrame).
destruct(before_mark_state _ _ _ _ _ Prefix)as(mid & Before & Data).
rewrite account_leaf_uses_hash_prefix in Before.
assert(HeapEn:heap_ptr_at en hp)by(unfold heap_ptr_at;now rewrite GlobEn).
assert(ScratchEn:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier)
by(unfold keccak_scratch_layout;now rewrite GlobEn).
assert(ForestEn:published_witness_forest en ws lo hi).
{ unfold published_witness_forest,witness_forest;rewrite MemEn,GlobEn;exact Forest. }
destruct(account_leaf_prefix_keeps_words en mid hp Me HeapEn Limit ScratchEn Before)
as(HeapMid & (Lower & LimitMid) & Keep).
pose proof(f_equal fst Data:memory mid=memory caller)as Mem.
pose proof(f_equal snd Data:globals mid=globals caller)as Globals.
assert(Funded:allocated_through(w2n hp)(globals caller)).
{ rewrite <-Globals;exists(heap_next hp(n2w 32));split;[exact HeapMid|lia]. }
pose proof(account_prefix_keeps_key en mid (strlit "ws")(or_introl eq_refl)(proj1 Me)Before)as Key.
pose proof(published_witness_forest_frame en caller ws hp lo hi ForestEn HeapEn Funded
ltac:(now rewrite <-Globals) (fun a A B=>eq_trans(eq_sym(f_equal(fun m=>m a)Mem))(Keep a ltac:(lia) B)))
as Published.
destruct Published as(bound & kinds & live & child & World & Root & _ & (Blocks & Graph & Values) & Sep & Live).
assert(found_ws=ws)by(rewrite World in Found;now injection Found);subst found_ws.
assert(root=child)by(rewrite Root in AtRoot;now injection AtRoot);subst root.
pose proof(f_equal (@memory _ _) EntryFrame:memory entry=memory caller)as EntryMem.
pose proof(f_equal (@globals _ _) EntryFrame:globals entry=globals caller)as EntryGlob.
pose proof(account_prefix_keeps_key en mid (strlit "mpt_nib_scratch")(or_intror eq_refl)(proj1 Me)Before)as Shift.
assert(NibEntry:FLOOKUP(globals entry)(strlit "mpt_nib_scratch")=Some(ValWord nib))
by(rewrite EntryGlob,<-Globals,Shift,GlobEn;exact Nib).
assert(Fits:w2n nib+64<=dimword 64)by(pose proof(w2n_lt ws);lia).
assert(Apart:forall a,witness_trie_cells kinds live a ->w2n a+8<=w2n nib \/w2n nib+64<=w2n a).
{ intros a A;right;pose proof(witness_cells_above_prefix bound (w2n ws+40) kinds live Blocks Sep a A);lia. }
apply(proj2(returned_witness_trie_lookup entry final kinds live child key nib lo hi present ptr len
Code ltac:(now rewrite EntryMem) ltac:(now rewrite EntryMem) Live R K NibEntry Fits Apart Lookup Hit)).
Qed.
End Qz20e8.

Module Qz20e9.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma cache_transfer {F}(x y:state 64 F) hp ws item:memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
witness_storage_cache x hp ws item ->witness_storage_cache y hp ws item.
Proof.
intros E D B(Binding & (Domain & WordAt) & Size & Older & Ready).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
split;[rewrite Gg;exact Binding|split].
- split;[rewrite D;exact Domain|unfold gas_cell in *;rewrite Mm;exact WordAt].
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame x y hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)Width eq_refl D B _).
intros b len a _ _;rewrite Mm;reflexivity.
Qed.
Lemma ws_slot_eval {F}(e:state 64 F) hp ws item:witness_storage_cache e hp ws item ->
eval e(panLang.Load One(Op asm.Add[Var Global(strlit "ws");panLang.Const(n2w 32)]))=Some(ValWord(table_address item)).
Proof.
intros(Binding & (Domain & WordAt) & _).
cbn. rewrite Binding. cbn.
assert(Z:(n2w 32+n2w 0)%w=(n2w 32:word 64))by(vm_compute;reflexivity). rewrite Z.
unfold gas_cell in WordAt. destruct(classical_dec _)as[_|No];[rewrite WordAt;reflexivity|exfalso;exact(No Domain)].
Qed.
Example trie_tables:
FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One)) /\ FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)) /\ arithmetic_reader 8(strlit "htab_get")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.

(* The writer of the witness cache in ws_storage_trie: its only htab_set call is reached after the
   htab_get probe misses and the decoder returns; there the cache table is the argument t, still ready,
   so the setter sees the output packet as an owner apart from the cache arrays. *)

Local Lemma seq_child_cases {F} a b(u:state 64 F) q x:lchild(Seq a b)u q x ->(q=a /\x=u) \/(q=b /\evaluate(a,u)=(None,x)).
Proof. intros St;inversion St;subst;[left|right];split;auto. Qed.



Lemma dec_child {F} k sh ex q(s:state 64 F) r t:lchild(Dec k sh ex q)s r t ->
r=q /\exists val,eval s ex=Some val /\t=set_var k val s.
Proof. intros St;inversion St;subst;split;[reflexivity|];eexists;split;[eassumption|reflexivity]. Qed.

Ltac bad_name H:=exfalso;first[discriminate H|(vm_compute in H;discriminate H)].




(* The whole ws_storage_trie run, hit or miss: the cache record keeps its slot, the new arrays of a
   growing insert stay apart from the owners, and every owned word (packet, peer rows) is unchanged. *)
Definition cache_export {F}(e t:state 64 F)(hp ws:word 64)(owns:word 64->N->Prop):=
exists stop item',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\witness_storage_cache t stop ws item' /\
apart_from owns item' /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory e a.
Lemma cache_export_transfer {F}(e x y:state 64 F) hp ws owns:memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
cache_export e x hp ws owns ->cache_export e y hp ws owns.
Proof.
intros E D B(stop & it & P & S & C & A & K).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
exists stop,it;split;[unfold heap_ptr_at in *;rewrite Gg;exact P|split;[exact S|split;[exact(cache_transfer x y stop ws it E D B C)|split;[exact A|]]]].
intros b len a O W;rewrite Mm;exact(K b len a O W).
Qed.

Theorem ws_trie_writer_export {F}(e t:state 64 F) root hp fp sp ws item owns v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32(witness_cache_regions ws owns)root ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
cache_export e t hp ws owns.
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
assert(Base:cache_export e e hp ws owns).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|split;[exact Ap|intros;reflexivity]]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1 & _ & Bu1 & _).
subst t u;apply(cache_export_transfer e e);[unfold memory_globals in *;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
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
assert(Keep2:forall b len a,owns b len ->contained_word b len a ->memory mid2 a=memory e a).
{ intros b len a Ob Ca;destruct(Bound b len Ob)as(B88 & _ & Bh);unfold contained_word in Ca.
rewrite(public_decoder_old_heap e2 mid2 hp fp sp nv a Me2 P2 O G2 ltac:(lia)).
- change(memory mid a=memory e a);rewrite Mm1;reflexivity.
- intro Bad;subst a.
assert(W24:w2n(n2w 0+n2w 24:word 64)=24)by(vm_compute;reflexivity).
rewrite W24 in Ca;lia. }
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
destruct(witness_cache_setter_retains_regions e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3 & arrays & P3' & Al3 & Span3 & CacheZ & ApZ & KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1 & _ & Br1 & _).
subst t u last u3.
apply(cache_export_transfer e z3);[unfold memory_globals in *;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(replace_arrays item arrays);split;[exact P3'|split;[lia|split;[exact CacheZ|split;[exact ApZ|]]]].
intros b len a Ob Ca;rewrite(KeepZ b len a Ob Ca);change(memory mid2 a=memory e a);exact(Keep2 b len a Ob Ca).
Qed.

(* The ws_storage_trie case of the routed setter clause (SetterRouting.incorporation_setter_caller):
   a setter-layout premise for this caller is replaced by the cache-entry invariant at its activation. *)
End Qz20e9.

Module Qz20ea.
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

Import Qzc09 Qz1 Qz44f Qz41a Qz18 Qz2ac Qz20e8 Qzc3d Qz81 Qz5 Qzc08 Qz1073 Qz20e6 Qz1d13 Qz159 Qz63 Qz4f Qzc0d Qz20e9.
Import Qz662 Qz673 Qz11c5 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Give the writer the read-only region preceding ws. The query need
   not be a key in the block or transaction tables. *)
Theorem trie_window {F}(e t:state 64 F)root hp fp sp ws item (owns:word 64->N->Prop) v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->
arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->
apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
88<=w2n root ->w2n root+32<=w2n ws ->
evaluate(cache_body,e)=(Some(panSem.Return v),t) ->
cache_export e t hp ws owns.
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun (b:word 64) len=>owns b len \/ (b=n2w 88 /\len=w2n ws+40-88)).
pose proof C as(_ & _ & _ & Before & Ready).
assert(Apart:apart_from X item).
{ intros b len c k [I|(-> & ->)] Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(instance_span e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(instance_span e hp item _ _ Ready (or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
(* A final unaligned query word can extend into the read-only ws
      header. Its full extent is still below the first cache segment. *)
assert(Query:owned_query 32 (witness_cache_regions ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a (j & J & ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold contained_word;rewrite(query_cell_address root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod (w2n root+j)8 ltac:(discriminate));lia. }
destruct(ws_trie_writer_export e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid
Query Run)as(top & next & Ptr & Grow & Cache & Clear & Keep).
exists top,next;split;[exact Ptr|split;[exact Grow|split;[exact Cache|split]]].
- intros b len c k I;exact(Clear b len c k (or_introl I)).
- intros b len a I;exact(Keep b len a (or_introl I)).
Qed.

Theorem trie_root_window {F}(s cache:state 64 F) hp fp sp lo hi (ws:word 64) empty code_hash:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->hi<=w2n hp ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
witness_leaf_interval s lo hi ->
88<=lo ->hi<=w2n ws ->
88<=w2n empty ->w2n empty+32<=w2n ws ->
reached cache_reader_body s cache_body cache ->
exists key,has_word cache(strlit "root")key /\88<=w2n key /\w2n key+32<=w2n ws.
Proof.
intros M Arena Order Bound Default Hash Witness Low High EmptyLow EmptyHigh Into.
destruct(returned_root_at_storage_cache s cache (proj1 M) Into)as(en & last & key & Frame & Run & Root).
pose proof(f_equal (@code _ _) Frame:code en=code s)as Code.
pose proof(f_equal (@memaddrs _ _) Frame:memaddrs en=memaddrs s)as Dom.
pose proof(f_equal (@globals _ _) Frame:globals en=globals s)as Globals.
assert(Map:mapped en)by(split;[rewrite Code;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
assert(Ar:arena_pointers en hp fp sp)by(unfold arena_pointers;now rewrite Globals).
assert(W:witness_leaf_interval en lo hi).
{ intros u v present ptr len Fm Eval Hit.
exact(Witness u v present ptr len(eq_trans Fm Frame)Eval Hit). }
destruct(returned_root_from_witness_interval en last hp fp sp lo hi empty code_hash (ValWord key)
Map Ar Order Bound ltac:(now rewrite Globals) ltac:(now rewrite Globals) W Run)
as(actual & Eq & Span).
injection Eq as <-.
exists key;split;[exact Root|destruct Span as[->|[A B]];lia].
Qed.

Theorem published_trie_export {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item (owns:word 64->N->Prop) v:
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
apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(cache_body,e)=(Some(panSem.Return v),t) ->
cache_export e t hp ws owns.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into
(h & f & p & Ar & Ord) (h' & P & Span & C) Sep Bounds Run.
unfold heap_ptr_at in P;rewrite(proj1 Ar)in P;injection P as <-.
pose proof(published_account_leaf_interval s hp ws nib lo hi M (proj1 A)
(proj1(proj2 O)) Layout Forest Floor Nib Room)as Leaf.
destruct(trie_root_window s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(root & R & L & U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
assert(Valid:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h)
by(intros b len I;destruct(Bounds b len I)as(Lb & Sz & HiB);lia).
destruct(trie_window e t root h f p ws item owns v (path_mapped _ _ _ _ M Into) R C Ar Ord
(proj1(proj2 Ord)) Low Sep Valid L U Run)as(top & next & Ptr & Grow & Ready).
exists top,next;split;[exact Ptr|split;[lia|exact Ready]].
Qed.
End Qz20ea.

Module Qz20eb.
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
Import Qzc09 Qz1eea Qz20da Qz20ea Qz3 Qz450 Qz44f Qz23 Qz41a Qz18 Qz2ac Qz5d5 Qz5f7 Qzc3d Qz630 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qzc08 Qz1e Qz1073 Qz11d0 Qz17e9 Qz1d13 Qz159 Qz63 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma trie_child_clock {F} root (start:state 64 F) q u v t w z:
reached root start q u ->evaluate(root,start)=(Some(panSem.Return v),t) ->
evaluate(q,u)=(Some(panSem.Return w),z) ->clock t<=clock z.
Proof.
intros Path Run Child.
assert(B:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(q,u)))).
{ clear -Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|exact(child_exit_clock _ _ _ _ H)]]. }
rewrite Run,Child in B;exact B.
Qed.

Theorem trie_reader input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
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
(forall u last top next,reached cache_reader_body s trie_suffix u ->
heap_ptr_at u top ->w2n top<=w2n heap_limit ->witness_storage_cache u top ws next ->
evaluate(trie_suffix,u)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists h,heap_ptr_at last h /\witness_storage_cache last h ws next) ->
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Tail Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(returning_account_witness_keeps_storage_cache_sr input ctxt s0 k sys x z lower hp hp ws item v D Sys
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
destruct(Tail u last top next Site Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|exact(conj(witness_cache_frame_eq last t fin ws next Exit Cf)Away)].
Qed.
End Qz20eb.

Module Qz20ec.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz382 Qz1 Qz378 Qz62d Qz32a Qz32b.
Import Qz1072 Qz20da Qz5bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3 Qz333 Qz3ac Qz3ad.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1063 Qz106c.
Import Qz1071 Qz106f Qz1070 Qz1067 Qz106d Qzab2 Qz318 Qz44a Qz44e Qz41a Qz450 Qz0 Qz608 Qz44d.
Import Qza23 Qzbcc Qz5f9 Qz67 Qz330 Qz876 Qz5ff Qz600.
Lemma trie_fresh_destination {F} (start:state 64 F) root (wrapper caller:state 64 F)(floor:N) call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qz3ad.writer_family)(functions guestAst)=true) ->
code start=guest_table ->reached Qz1e.entry_call start root wrapper ->output_tail_floor_check root=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->pointer_property(above_floor floor)wrapper ->
reached root wrapper call caller ->
exists dst,has_word caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(Qza23.scoped_sole_parent root mark seq start wrapper caller call Parent S1 S2 Ex Off At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Qza23.scoped_sole_parent root seqmark bind start wrapper mid seq Grand S1 S2 Gex Goff Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(path_code _ _ C _ _ Alloc)as Ce.
unfold bind,packet_alloc_bind in Step;inversion Step;subst;
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Example trie_floor:output_tail_floor_check trie_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Theorem trie_suffix_hash_word {F}(start suffix u t:state 64 F) cap a rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start trie_suffix suffix ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->w2n sponge_frontier<=w2n a ->
reached trie_suffix suffix hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Floor:pointer_property(above_floor(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents trie_suffix suffix u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
pose proof(path_code _ _ C _ _ Visit)as Cc.
destruct(reader_hash_kind trie_suffix suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply exact_account_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(trie_fresh_destination start trie_suffix suffix caller (w2n cap) account_hash hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_account_hash_workspace start caller account_hash M B eq_refl All) Enter Run).
- apply exact_storage_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(trie_fresh_destination start trie_suffix suffix caller (w2n cap) storage_hash storage_hash_tail (strlit "h")32 storage_hash_site storage_hash_seq_mark storage_hash_bind_mark);
first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_storage_hash_workspace start caller storage_hash M B eq_refl All) Enter Run).
Qed.
End Qz20ec.

Module Qz20ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzfe2 Qz20ec Qz20da Qz3 Qz17c Qz44f Qz378 Qz18 Qz8e9 Qz5d5 Qze1 Qz630 Qz81 Qze3 Qz8e8 Qz5 Qz1e Qz106d Qz159 Qz4f Qzab6.
Import Qz629.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=trie_suffix.


Definition suffix_writer(f:funname):=existsb(fun k=>bool_decide(f=k))
(map strlit["trie_lookup";"keccak256";"rlp_validate_items"]).
Local Example suffix_keeps_nibble : keeps_key nibble_key after_mpt_calls body=true.
Proof. vm_compute; reflexivity. Qed.
Theorem trie_older_word {F}(start s t:state 64 F)rv nib cap a lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n a ->w2n nib+64<=w2n a ->w2n a+8<=w2n cap ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros M Base Root U P H Hi Nib Floor Low End Run Cut.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
refine(checked_returning_heap_frame body s (word_points_to a(memory s a)) suffix_writer 14 body C _ ltac:(vm_compute;reflexivity) s t rv (reached_root _ _) Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold suffix_writer in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) K Low Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(trie_suffix_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.
End Qz20ed.

Module Qz20ee.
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
Import Qzc09 Qz20eb Qz20da Qz20ed Qz3 Qz17c Qz450 Qz44f Qz23 Qze2e Qz41a Qz18 Qz2ac Qz5d5 Qzc3d Qz81 Qz11c8 Qzc54 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz1073 Qz11d0 Qz1d13 Qz159 Qz63 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition reader_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example ws_frame:
forallb(Qz17c.entry_ok (strlit "ws") reader_member)(functions guestAst)=true /\
keeps_key (strlit "ws") reader_member trie_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem trie_tail input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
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
(run_keeps_key _ _ (proj1 ws_frame)(trie_suffix,s)Code(proj2 ws_frame)_ _ Run) _).
intros b n a Region Cell.
destruct Work as(Floor & _ & _ & nib & K & Low).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys trie_suffix s D Sys At)as Eq.
destruct C as(_ & _ & _ & End & Ready).
assert(Range:w2n ws<=w2n a /\w2n a+8<=w2n hp).
{ unfold contained_word in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia.
- destruct(instance_span s hp item b n Ready Seg);lia. }
exact(trie_older_word start s t ret nib hp a lower M (declaration_base _ _ _ D) Root U P H Limit
(eq_trans Eq K) ltac:(lia) ltac:(lia) (proj2 Range) Run Time).
Qed.

Theorem trie_reader_complete input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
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
refine(trie_reader input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item owns ret D Sys At U P
Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds _ Run Time).
intros u last top next Site Hu Lim Cu Body Cut.
exact(trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu Lim Cu Body Cut).
Qed.
End Qz20ee.

Module Qz20ef.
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
Import Qz20eb Qz20ee Qz3 Qz44f Qz23 Qze2e Qz41a Qz18 Qz2ac Qz5d5 Qzc3d Qz1067 Qz81 Qz11c8 Qz54 Qz150f Qze3 Qz5 Qzc08 Qz1e Qz11d0 Qz1d13 Qz159 Qz63 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition reader_ready {F}(s:state 64 F)ws:=
guest_arenas s /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\
exists lo hi empty code_hash,published_witness_forest s ws lo hi /\
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) /\
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) /\
88<=lo /\hi<=w2n ws /\88<=w2n empty /\w2n empty+32<=w2n ws.

Theorem after_mark_cache input ctxt s0 k sys s t lower hp ws item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next.
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Sep Bounds Run Time.
unfold heap_ptr_at in H.
assert(Same:h=hp)by(unfold arena_pointers in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached after_storage_mark s cache_reader_body e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:published_witness_forest e ws lo hi).
{ apply(published_witness_forest_frame s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(trie_reader_complete input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|exact(conj(witness_cache_frame_eq z t top ws next Frame Ready)Away)].
Qed.
End Qz20ef.

Module Qz20f0.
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
Import Qzc09 Qz20d6 Qz1f38 Qz1f31 Qz20ef Qzd4 Qz3 Qze2e Qz5d5 Qz1390 Qz1067 Qz81 Qz11c8 Qz5 Qz670 Qzc08 Qz1e Qz1f29 Qz1ef6 Qz159 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import SourceSemantics.

Theorem after_mark_cache_placement input ctxt s0 k sys s t lower hp ws item (owns:word 64->N->Prop) ret pl bs msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
w2n hp<=w2n heap_limit ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
cache_placed s ws bs ->cache_locations pl bs msg item ->
reader_ready s ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
cache_placed t ws bs /\
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\
apart_from owns next /\cache_locations pl bs msg next.
Proof.
intros D start main Sys At U P Work H Cache Limit PL BM MH (lo & hi & Min & Placed) Locations Reader Away Bounds Run Time.
pose proof Work as(Sponge & _ & _ & nib & K & Floor).
assert(Low:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
pose proof Cache as(_ & (_ & Slot) & _ & Span & Ready).
pose proof(proj2(instance_span s hp item (table_address item)88 Ready (or_introl(conj eq_refl eq_refl))))as Space.
set(hold:=fun b len=>owns b len \/ (b=ws /\len=w2n(table_address item)-w2n ws) \/
(b=bs /\len=w2n msg+176-w2n bs)).
assert(Sep:apart_from hold item).
{ intros b len c width [Own|[(-> & ->)|(-> & ->)]] Seg.
- exact(Away b len c width Own Seg).
- left;pose proof(instance_segment_after_header s hp item Ready c width Seg);lia.
- destruct(Locations c width Seg);unfold segment_apart;lia. }
assert(Range:forall b len,hold b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Own|[(-> & ->)|(-> & ->)]];[exact(Bounds b len Own)|lia|].
pose proof(Locations (table_address item)88 (or_introl(conj eq_refl eq_refl))).
destruct Placed as(tab & _ & _ & _ & _ & Ptr & Gap & _).
unfold gas_cell in Slot;rewrite Slot in Ptr;injection Ptr as <-;lia. }
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi _ Placed Slot Span).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
pose proof(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower hold D Sys At U P H Limit Work Cache Sep
ltac:(rewrite Run;exact Time))as Sites.
intros a L B.
refine(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower hold D Sys At U P H Limit
(eq_trans Eq K) ltac:(lia) ltac:(lia) _ Sites Run Time).
exists ws,(w2n(table_address item)-w2n ws).
split;[right;left;auto|split;[unfold contained_word;lia|apply Range;right;left;auto]].
- destruct(after_mark_cache input ctxt s0 k sys s t lower hp ws item hold ret D Sys At U P Work H Cache Reader Sep Range Run Time)
as(stop & next & Ptr & New & Apart).
exists stop,next;split;[exact Ptr|split;[exact New|split]].
+ intros b len c width Own;exact(Apart b len c width (or_introl Own)).
+ intros c width S.
specialize(Apart bs (w2n msg+176-w2n bs)c width (or_intror(or_intror(conj eq_refl eq_refl))) S).
pose proof New as(_ & _ & _ & Gap & Next).
pose proof(instance_segment_after_header t stop _ Next c width S);unfold segment_apart in Apart;lia.
Qed.
End Qz20f0.

Module Qz20f1.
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
Import Qz20d8 Qz20d9 Qz1c13 Qz182c Qz1f1e Qz1ef7 Qz8b7 Qz3 Qz1386 Qz44f Qz184e Qz23 Qzd52 Qz18 Qz8e9 Qz2ac Qz5d5 Qz1067 Qz81 Qzc54 Qze3 Qz5 Qzc08 Qz1e Qz1ef6 Qz1077 Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem storage_cache_post input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret ws item kb:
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
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\
apart_from(storage_resume_regions s bs pl rows n bo arr tx log builder msg fence first L kb)next) ->
exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time C (top & next & Ptr & Ready & Apart).
destruct(storage_witness_split input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(_ & Rt).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & Bs & Ts & _) & _ & Ext & _) & _).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & (hq & o & f & w & Hq & Aq & _ & _ & _ & _ & _ & _ & Bt & Tt & _) & _) & _).
pose proof(heap_fold t top hq Ptr Hq)as E;subst hq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & P & Span).
pose proof(heap_fold t top q Ptr P)as Eq;subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(resume_export s t bs pl rows n bo arr tx log builder msg fence first L kb ws item hp C Ext H
ltac:(intros z Z;rewrite(heap_fold t top z Ptr Z);exact Aq) (eq_trans Bt(eq_sym Bs)) (eq_trans Tt(eq_sym Ts)) D Byte).
exists top,next;split;[exact Ptr|split;[exact Span|split;[exact Ready|split;[exact Apart|]]]].
intros b len a Part W.
destruct(storage_read_bounds head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp
Gs Rs H Sponge PL BL After O BA b len Part)as(Lb & Sz & Hi & Above).
pose proof(Above a W).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time].
Qed.
End Qz20f1.

Module Qz20f2.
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
Import Qz8e7 Qz8e8 ProtectedGlobal Qz17c Qz318 Qz3ad Qz3ae Qz5bf Qz3ab Qz333 Qz3ac.
Import Qz8e9.

Theorem mpt_initializer_root_pointers {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord hp) /\
FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)nibble_key=Some(ValWord nib) /\
w2n hp+32<=w2n hash /\w2n hash+32<=w2n nib.
Proof.
intros C H Hi E;change(evaluate(allocation_prefix nibble_first(Seq(allocate_global_bytes nibble_key 64)nibble_suffix),s)=(Some(panSem.Return ret),t))in E.
destruct(returning_sequence (allocate_global_bytes (strlit "empty_trie_root")32) _ s t ret eq_refl E)as(a & R & Tail).
destruct(allocate_global_layout s a _ 32 hp C H Hi eq_refl R)as(Aft & AHi & _ & Ga).
set(hash:=heap_next hp(n2w 32))in *.
assert(Ha:heap_ptr_at a hash)by(unfold heap_ptr_at;rewrite Ga,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ R)C)as Ca.
destruct(returning_sequence (allocate_global_bytes(strlit "empty_code_hash")32) _ a t ret eq_refl Tail)as(b & S & Rest).
destruct(allocate_global_layout a b _ 32 hash Ca Ha AHi eq_refl S)as(Bft & BHi & _ & Gb).
set(nib:=heap_next hash(n2w 32))in *.
assert(Hb:heap_ptr_at b nib)by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ S)Ca)as Cb.
destruct(returning_sequence (allocate_global_bytes nibble_key 64) nibble_suffix b t ret eq_refl Rest)as(c & Nib & After).
destruct(allocate_global_layout b c _ 64 nib Cb Hb BHi eq_refl Nib)as(_ & CHi & _ & Gc).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Nib)Cb)as Cc.
set(cnext:=heap_next nib(n2w 64))in *.
assert(Hc:heap_ptr_at c cnext)by(unfold heap_ptr_at;rewrite Gc,!FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence mpt_hash_allocation _ c t ret eq_refl After)as(d & Alloc & Tail2).
destruct(allocate_global_layout c d _ 40 cnext Cc Hc CHi eq_refl Alloc)as(_ & DHi & _ & Gd).
set(dnext:=heap_next cnext(n2w 40))in *.
assert(Hd:heap_ptr_at d dnext)by(unfold heap_ptr_at;rewrite Gd,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cc)as CodeAfterAllocation.
destruct(returning_sequence mpt_key_allocation mpt_after_allocations d t ret eq_refl Tail2)as(z & Key & Finish).
destruct(allocate_global_layout d z _ 16 dnext CodeAfterAllocation Hd DHi eq_refl Key)as(_ & _ & _ & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)CodeAfterAllocation)as Cz.
assert(Keep:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 6) mpt_after_allocations K z t _ Cz Finish). }
exists hash,nib;repeat split;try assumption;rewrite Keep by(vm_compute;reflexivity);rewrite Gz,Gd,Gc,Gb,Ga,!FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz20f2.

Module Qz20f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2 Qz44c.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae.
Import Qz7c1 Qz8d4.
Import Qz8df Qz1c3 Qzfda Qz876 Qz32a Qz600 Qz5bf Qz3ad Qz3ab Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz17c Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a.
Local Opaque guestAst guest_table message_wrapper.
(* The block output record is allocated above the permanent sponge, so every observer of the
   block record sees sponge_frontier<=bo as well as bo+88<=heap_ptr. *)
Import SourceSemantics.
Import Qz11c0 Qzfdf Qz17ec Qz11c8 Qzc0d Qz41a Qz927 Qzc06 Qzc08 Qz670.
Import Qz20f2 Qz8e8 Qze2d Qz8e9 Qz63 Qz17c.
Local Example root_prefix_exclusions:forallb(excluded_entry alloc_output_mark before_database_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma before_output_roots {F} a b (s dest:state 64 F) p:
code s=guest_table ->alloc_output_mark(Seq a b)=false ->excludes_site alloc_output_mark before_database_calls a=true ->alloc_output_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ root_prefix_exclusions _ _ _ _ C Early Tail);congruence|eauto].
Qed.

Local Example roots_after_mpt:
forallb(fun k=>forallb(Qz17c.entry_ok k after_mpt_calls)(functions guestAst) &&
keeps_key k after_mpt_calls after_mpt_startup) [strlit "empty_trie_root";strlit "empty_code_hash";nibble_key]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem output_descendant_root_constants {F}(s u:state 64 F) p q t:
mapped s ->base_addr s=n2w sourceBase ->alloc_output_mark p=true ->
reached Qz1e.entry_call s p u ->reached p u q t ->
exists root hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord root) /\
FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)nibble_key=Some(ValWord nib) /\
sourceBase<=w2n root /\w2n root+32<=w2n nib.
Proof.
intros M Base Mark Path Desc;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q0 & t0 & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_output_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_output_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_output_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
destruct(before_output_roots mpt_ssz_start _ c u p (eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
pose proof(mapped_preserved _ _ _ _ Ssz Mc)as Md.
destruct(before_output_roots mpt_start _ d u p (proj1 Md) eq_refl eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall p(x y:state 64 F),arena_check checkpoint_env p=true ->
mapped x ->guest_arenas x ->evaluate(p,x)=(None,y) ->guest_arenas y).
{ intros a0 x y Safe Map A Run;exact(arena_check_sound _ checkpoint_env_sound a0 Safe x y None Map A Run Logic.I). }
pose proof(first_initializer_arenas entry a M Base Mem)as Aa.
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha)as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac Ssz)as(hp & fp & sp & (Ptr & _) & Low & Hi & _).
pose proof(reached_trans _ _ _ _ _ _ T5 Desc)as Runtime.
assert(Keep:forall k,List.In k [strlit "empty_trie_root";strlit "empty_code_hash";nibble_key] ->
FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k InK;pose proof roots_after_mpt as R;rewrite List.forallb_forall in R.
apply R,Bool.andb_true_iff in InK as(Closed & Safe).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md)) Safe Runtime)). }
destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs1 & pc1 & locals1 & sh1 & val1 & z1 & Args1 & Look1 & Run1 & Other1 & Eq1).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look1)as BodyEq.
rewrite BodyEq in Run1.
destruct(mpt_initializer_root_pointers (set_locals locals1(dec_clock d)) z1 hp val1 (proj1 Md) Ptr Hi Run1)as(hash & nib & R & H & N & E1 & E2).
assert(GlobalEq:globals e=globals z1).
{ rewrite Eq1; reflexivity. }
exists hp,hash,nib;split.
- rewrite (Keep (strlit "empty_trie_root") (or_introl eq_refl)),GlobalEq; exact R.
- split.
+ rewrite (Keep (strlit "empty_code_hash") (or_intror (or_introl eq_refl))),GlobalEq; exact H.
+ split.
* rewrite (Keep nibble_key (or_intror (or_intror (or_introl eq_refl)))),GlobalEq; exact N.
* split;[exact Low|lia].
Qed.
End Qz20f3.

Module Qz20f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz8b9 Qz8bd Qz8be Qz13a8 Qz6ad Qz8e6 Qz44f Qz8e9 Qz17c ProtectedGlobal Qz8db Qzac7 Qz8bc Qz1 Qzac8.
Local Abbreviation sys:=(function_body guestFn_process_checked_system_transaction).
Import Qzfda Qz1c3 Qz876 Qz32a.
Definition before_request_system f:=negb(existsb(fun k=>bool_decide(k=f))
[strlit "process_checked_system_transaction";strlit "process_unchecked_system_transaction";strlit "process_general_purpose_requests"]).
Example output_before_system_check:
forallb(cut_entry alloc_output_mark system_body_marker before_request_system)(functions guestAst)=true /\
before_cut alloc_output_mark system_body_marker before_request_system Qz1e.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem system_output_ancestor {F}(start s:state 64 F)p:
code start=guest_table ->system_body_marker p=true ->alloc_output_mark p=false ->
reached Qz1e.entry_call start p s ->
exists out,reached Qz1e.entry_call start output_init out /\reached output_init out p s.
Proof.
intros C Target NotCut At;destruct output_before_system_check as(Closed & Allowed).
assert(Fails:before_cut alloc_output_mark system_body_marker before_request_system p=false).
{ destruct p;cbn[before_cut] in *;try rewrite NotCut;try rewrite Target;reflexivity. }
destruct(reached_cut _ _ _ Closed _ _ _ _ C Allowed Fails At)as(q & out & Mark & Root & Tail).
pose proof(reached_selected alloc_output_mark _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End Qz20f4.

Module Qz20f5.
Import Qz450.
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
Import Qz20eb Qz20ee Qz3 Qz44f Qz23 Qze2e Qz41a Qz18 Qz2ac Qz5d5 Qzc3d Qz1067 Qz81 Qz11c8 Qz54 Qz150f Qze3 Qz5 Qzc08 Qz1e Qz11d0 Qz1d13 Qz159 Qz63 Qzc0d.
Import Qz20ef Qz20f3 Qz18e0 Qz20f4 Qz1c3 Qz5f7 Qz318 Qz459 Qz454 Qzc3f Qz11ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition storage_read_mark(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "ws_get_storage")
|_=>false end.
Local Example read_excluded:
forallb(excluded_entry storage_read_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry storage_read_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem system_reader_ready input ctxt s0 k sys s lower ws bs lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->lower<=clock s ->
88<=lo ->block_witness_forest s ws bs lo hi ->reader_ready s ws.
Proof.
intros D start main Sys At U P Work Time Lo Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(system_output_ancestor start sys main (proj1 M) eq_refl eq_refl Sys)as(out & Init & Before).
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(paired_source_arena storage_read_mark start s after_storage_mark lower (proj1 read_excluded)(proj2 read_excluded)
eq_refl eq_refl _ _ _ M Base U P _ (reached_trans _ _ _ _ _ _ Sys At) Time).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
+ vm_compute;reflexivity.
- split;[exact(output_descendant_sponge start out s output_init after_storage_mark M Base eq_refl Init Path)|].
destruct(output_descendant_root_constants start out output_init after_storage_mark s M Base eq_refl Init Path)
as(root & hash & nib & T & H & K & Low & End).
destruct Work as(_ & _ & _ & n & Kn & Fit).
pose proof(eq_trans(eq_sym K)(eq_trans (initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At) Kn))as E;injection E as <-.
exists lo,hi,root,hash;split;[exact(block_witness_forest_at_state s ws bs lo hi Forest)|].
split;[exact T|split;[exact H|]].
destruct Forest as(_ & _ & _ & High);unfold sourceBase in Low;lia.
Qed.
End Qz20f5.

Module Qz20f6.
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
Import Qz20d8 Qz20d9 Qz20f0 Qz20f1 Qz1c13 Qz1f32 Qz1f38 Qz182c Qz1f31 Qz1f1e Qz1ef7 Qz20f5 Qz10d5 Qzc3f Qz8b7 Qz3 Qz1857 Qz44f Qz184e Qzd52 Qz8e9 Qz5d5 Qz1067 Qz81 Qz11c8 Qz5 Qz1e Qz8f2 Qz1f29 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzc08 Qz20ef.
(* Any region already allocated below the old cursor and apart from the
   witness table stays apart, including when its arrays move. *)
Definition cache_carry (hp:word 64) item next:Prop:=
forall X:word 64->N->Prop,apart_from X item ->
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
apart_from X next.

Theorem storage_cache_placed_post input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret ws item kb:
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
w2n(block_key_address bs)+64<=w2n log ->88<=w2n kb ->w2n kb+32<=w2n pl ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->
cache_placed s ws bs ->cache_locations pl bs msg item ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
cache_placed t ws bs /\
exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
forall h,heap_ptr_at s h ->cache_carry h item next.
Proof.
intros D start builder G R X Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound KeyGap K88 Kpl Work PW Placed Loc C Sep Run Time.
pose proof(proj1 C)as(hp & H & _ & Limit & _ & Ready).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & Bs & _) & _) & _).
unfold heap_ptr_at in Hq;rewrite H in Hq;injection Hq as <-.
pose proof Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
assert(Block:Qzc3f.block_witness_forest s ws bs beg last).
{ refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ (proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(system_reader_ready input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work
(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)) Min Block)as Reader.
set(owns:=storage_resume_regions s bs pl rows n bo arr tx log builder msg fence first L kb).
assert(Fit:forall base len,owns base len ->88<=w2n base /\24<=len /\w2n base+len<=w2n hp).
{ intros base len [I|[(-> & ->)|(-> & ->)]].
- destruct(storage_read_bounds head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp
Gs Rs H Sponge PL BL After O BA base len I)as(Lb & Sz & Hi & _);auto.
- pose proof(Qz10d5.block_key_above_record bs ltac:(pose proof(w2n_lt hp);lia));lia.
- lia. }
destruct(after_mark_cache_placement input ctxt s0 k sys s t lower hp ws item owns ret pl bs msg D Sys At U P Work
H Ready Limit PW ltac:(lia) ltac:(lia) Placed Loc Reader
(resume_regions_apart s bs pl rows n bo arr tx log builder msg fence first L kb ws item C Sep) Fit Run Time)
as(Pt & top & next & Ptr & New & Apart & Locations).
pose proof(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready
(storage_cache_gap_at s bs pl rows n bo arr tx log builder msg fence first L ws item kb C Sep)
ltac:(rewrite Run;exact Time))as Sites.
destruct(storage_cache_post input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret ws item kb D Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound Sites Run Time C
(ex_intro _ top(ex_intro _ next(conj Ptr(conj New Apart)))))as(row & Ct & Gap).
pose proof(proj1 Ct)as(h & _ & _ & _ & _ & _ & (_ & A) & _ & _ & R1).
pose proof New as(_ & (_ & B) & _ & _ & R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite <-(read_ready_instance t h row R1),<-(read_ready_instance t top next R2),Same;reflexivity).
subst row;split;[exact Pt|exists next;split;[exact Ct|split;[exact Gap|split;[exact Locations|]]]].
intros h0 P0 X0 Away Bounds.
unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-.
destruct(after_mark_cache input ctxt s0 k sys s t lower hp ws item X0 ret D Sys At U P Work H Ready Reader Away Bounds Run Time)
as(stop0 & row0 & _ & (_ & (_ & Name) & _ & _ & R0) & Keep).
pose proof New as(_ & (_ & SlotNext) & _). rewrite SlotNext in Name;injection Name as Same0.
assert(row0=next)by(rewrite <-(read_ready_instance t stop0 row0 R0),<-(read_ready_instance t top next R2),<-Same0;reflexivity).
now subst row0.
Qed.
End Qz20f6.

Module Qz20f7.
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
Import Qz1f0d Qz1c13 Qz20d6 Qz1f38 Qz20d7 Qz182c Qz20f6 Qz184b Qz1f31 Qz1c32 Qz1f1f Qz1f1e Qz1f20 Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz184e Qzd52 Qze2e Qz18 Qzdf7 Qz185f Qz1c4f Qz2ac Qz5d5 Qz1067 Qz630 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz1631.
Import Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Lemma cache_placed_slab {F}(s t:state 64 F) ws bs item kb pl rows n bo arr tx log builder msg fence first:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->
(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
cache_placed t ws bs.
Proof.
intros C (l & h & Min & P) Keep.
pose proof(proj1 C)as(hp & _ & _ & _ & _ & _ & (_ & Slot) & _ & Span & _).
pose proof P as(tab & b & k & v & c & S & Fit & _).
unfold Qzd4.gas_cell in Slot.
rewrite S in Slot;injection Slot as Eq.
exists l,h;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l h tab P S);[now rewrite Eq|].
intros a L U;apply Keep;lia.
Qed.

Lemma cache_placed_eq {F}(s t:state 64 F) ws bs:
state_frame t=state_frame s ->cache_placed s ws bs ->cache_placed t ws bs.
Proof.
intros E H;change(cache_placed(state_frame t)ws bs);rewrite E;exact H.
Qed.

Theorem original_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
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
account_block_key c bs addr ->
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
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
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
End Qz20f7.

Module Qz20f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2064 Qz2091 Qz205f Qz208f Qz133e Qz1f4d Qz8b7 Qz1b4 Qzf Qz1da Qz189a Qz31b Qzf46 Qz2e5.
Open Scope N_scope.

Import Qz6f6 Qz1874 Qz3b9 Qz3ce Qz3cb Qz1b3 Qz2ac Qz8b1 Qzd7b Qzfb0 Qzd4 Qz6f5 BBCopy Qz1bb6 Qz54.
Local Opaque evaluate guestAst.


Import Qz2092.
Definition past_meter {F}(head:state 64 F) cut:Prop:=
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
cut<clock x ->metered_head x.

(* For a step ending strictly above cut, the input clock is strictly
   above cut+1. Its ranges therefore follow from a smaller induction. *)
End Qz20f8.

Module Qz20f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20b0 Qz20f8 Qz2092 Qz208f Qz8b7 Qz3 Qz1a9 Qz1b3 Qz189a Qz133e Qz18 Qz1da Qz2e5 Qz2c Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz1e Qz1cec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.




Import Qzf46 Qzf Qz1b4.
Lemma funded_dispatch_origin {F}(start sys head x:state 64 F) lower:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call x ->
lower<=clock(snd(evaluate(main,sys))) ->
exists pre,Qzf46.driver_prefix head pre /\enters_loop frame_guard pre=true /\
lower<clock pre /\state_frame x=state_frame pre.
Proof.
intros main M Root Path At Time.
destruct(system_dispatch_prefix start sys head x (proj1 M) Root Path At)as(pre & Prefix & On & Eq).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head pre Prefix))as Visit.
destruct(frame_loop_enter pre On)as(w & G & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Cut:lower<clock pre).
{ pose proof(reached_return_time _ _ _ _ Iter)as End.
destruct(evaluate(frame_iteration,dec_clock pre))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock pre-1)in Le.
change(lower<=clock(snd(evaluate(main,sys))))in Time.
change(clock(snd(evaluate(main,sys)))<=clock last)in End;lia. }
exists pre;exact(conj Prefix(conj On(conj Cut Eq))).
Qed.




Import Qz20c4.
Import ListNotations.
Definition beacon_writer_bytes:list N:=
[49;59;60;63;71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].

Lemma funded_dispatch_byte {F}(x:state 64 F) v:
v<>93 ->read_writer x v ->(forall op,~packet_range_failure x op) ->List.In v beacon_writer_bytes.
Proof.
intros No [W|(_ & Bad)] Safe;[|exfalso;exact(Safe _ Bad)].
assert(Check:forallb(fun n=>existsb(N.eqb n)(93::beacon_writer_bytes))packet_writers=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v W)as I.
apply existsb_exists in I as(n & In & E);apply N.eqb_eq in E;subst n.
destruct In as[Eq|In];[congruence|exact In].
Qed.
End Qz20f9.

Module Qz20fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20b0 Qz20f9 Qz20f8 Qz2092 Qz3 Qz1c1f Qz189f Qz1a9 Qz1b4 Qz3d1 Qz127b Qz189a Qz18 Qz1da Qz1374 Qz2c Qz5d5 Qz5f7 Qz81 Qz54 Qz1981 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qzf46 Qzf.
(* The arena proof uses the system return bound. The bank and gas facts
   need only the particular head that supplied the dispatch. *)
Definition layout_funding (start head a:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
exists cut pre,lower<=cut /\Qzf46.driver_prefix head pre /\enters_loop frame_guard pre=true /\
cut<clock pre /\state_frame a=state_frame(dec_clock pre) /\
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut /\
past_meter head cut.

Theorem layout_funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call a ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->
guest_arenas a /\copy_ready a /\
exists root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) /\xinv ev rec tail l a /\
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\placed_frame_buffer a ev.
Proof.
intros main M Base U P Sys Path At Time (cut & pre & Le & Prefix & On & Strict & Frame & Before & Past).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buffer).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges pre a (Past pre Prefix On ltac:(lia)) Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End Qz20fa.

Module Qz20fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1ef9 Qz1c09 Qz1f0d Qz20ae Qz20b2 Qz20b1 Qz20c8 Qzd4 Qz17c Qz138d Qz189f Qzd7b Qz1a9 Qz18c6 Qz1376 Qz8b1 Qz127b Qz1321 Qz18 Qz1374 Qz2c Qz2ac Qz81 Qz54 Qz138e Qz5 Qz670 Qz1e Qz159 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

(* In scratch this condition is automatic. After relocation, reserve the
   vector against both the message tables and the witness storage cache. *)
Definition cache_log_ready {F}(s:state 64 F) bs tx msg fence first:Prop:=
log_ready s bs tx msg fence first /\
forall ev,active_child s ev ->forall l data cap,gas_cell s ev 88=panSem.Word l ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->
forall ws item,live_cache s ws item ->forall base len,cache_regions ws item base len ->
segment_apart base len data (8*cap).

Lemma log_cache_storage {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item:
full_packet s ev rec ->gas_cell s ev 88=panSem.Word l ->active_child s ev ->
cache_log_ready s bs tx msg fence first ->live_cache s ws item ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
frame_log_storage s ev l hp (fun a=>lookup_layout_cell bs tx msg ((old++fresh)++warm) a \/
exists base len,cache_regions ws item base len /\contained_word base len a).
Proof.
intros Act Slot E (Res & Extra) Cache Layout.
destruct(reserved_log_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act Slot (Res ev E) Layout)as(data & count & cap & H & Hi & Vec & Pos & Fit & Low & Top & Gap & Apart).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a [Cell|(base & len & R & W)];[exact(Apart a Cell)|].
pose proof Cache as(h & Hh & _ & _ & Ws & Live).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(cache_regions_fit s hp ws item Ws Live base len R)as(_ & _ & Bound).
unfold contained_word in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Extra ev E l data cap Slot (proj1 Vec)(proj2(proj2 Vec))Small D ws item Cache base len R).
unfold segment_apart in Extra;lia.
Qed.

Theorem log_dispatch_cache {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
cache_log_ready s bs tx msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Site Range Fetch N X Buf Arena Ready LogReady Call Cache kb Key.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E & _) & _) & (Act & _) & _ & L88).
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & H64 & Gas & Align & _).
assert(K:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,s) (proj1 Ms) eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(cache_frame_eq t (state_frame t) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
destruct(cache_frame_eq (state_frame s) s ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Input)
as(Live & Apart & KeyBuf & hp & old & fresh & warm & Layout & Sep).
pose proof(log_cache_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item Act L88 E LogReady Live Layout)as Storage.
destruct(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as(_ & Bs & Ts & Keep & _ & stop & Ptr & Al & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
split.
- destruct Live as(h & H & _ & _ & Low & C).
pose proof(proj1 Layout)as H0;unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp stop ws item C (proj1 Bounds) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
+ intros base len a R W;apply Keep;right;exists base,len;auto.
- split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds Bs Ts D B (fun a A=>Keep a(or_introl A))).
Qed.
End Qz20fb.

Module Qz20fc.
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
Import Qz20fb Qz1c09 Qz1c13 Qz20af Qz20b8 Qz20b1 Qz20b4 Qz1efa Qz1f1e Qz8b7 Qz189f Qz1684 Qz184e Qz18c6 Qz1466 Qzd52 Qz1321 Qze99 Qz5 Qz670 Qzc08 Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1f50 Qz1432.
Lemma lookup_rows_unique {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first top os fs wm ->
hp=top /\old=os /\fresh=fs /\warm=wm.
Proof.
intros(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & T & W & (E & _) & _)
(P & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & T' & W' & (E' & _) & _).
split;[unfold heap_ptr_at in H,P;rewrite H in P;now injection P|].
split.
- refine(bound_reusable_rows_unique s hp top bs _ old os O O' _ _).
+ intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
+ intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- split.
+ refine(bound_reusable_rows_unique s hp top tx _ fresh fs T T' _ _).
* intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
* intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
+ refine(bound_reusable_rows_unique s hp top msg _ warm wm W W' _ _).
* intros q I;exact(proj1(E q(in_or_app _ _ _(or_intror I)))).
* intros q I;exact(proj1(E' q(in_or_app _ _ _(or_intror I)))).
Qed.

Definition log_layout_ready {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
cache_log_ready s bs tx msg fence first /\
beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma scratch_log_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:
scratch_log s ->log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros S;split.
- split;intros ev A l data cap Slot Data Cap Small D;pose proof(S ev A l data Slot Data);lia.
- now left.
Qed.

Lemma log_layout_storage {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm:
let builder:=BuilderKeyBuffer buf in
xinv ev rec tail l s ->w2n log+journal_bytes<=w2n tx ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
storage_cache_gap bs pl bo tx log msg fence L0 item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 ->
log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
exists L,storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
frame_log_storage s ev l hp (fun a=>log_row_cell bs tx msg log (L++(old++fresh)++warm)a \/w2n a+8<=w2n bs \/
exists base len,cache_regions ws item base len /\contained_word base len a).
Proof.
intros builder X After Prefix Lay Gap0 Live ((_ & Extra) & Ready).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_ & _ & _ & L88).
pose proof Live as(prior & (rn & State) & Floor).
destruct(beacon_log_storage s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After
(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L0 State))Floor)) Ready)
as(R & top & os & fs & wm & Rows & Lookup & Storage).
destruct(lookup_rows_unique s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm Lay Lookup)
as(<- & <- & <- & <-).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 R Live Rows)
as(items & Common & Sub).
exists items;split.
{ intros b k c len J Seg;apply(Gap0 b k c len);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(r & Hit & S)]]]]]]];try tauto.
do 7 right;exists r;exact(conj(proj1(Sub r Hit)) S). }
split;[exact Common|].
pose proof Lay as(_ & _ & _ & BT & TF & _).
destruct Storage as(data & count & cap & Pt & Hi & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a [Cell|[U|(base & len & Reg & W)]].
+ apply Clear;left.
destruct Cell as[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];try solve[unfold log_row_cell,lookup_layout_cell;tauto].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj2(Sub r I))|now right].
+ apply Clear;right;lia.
+ pose proof(proj1 Prefix)as(h & Hh & _ & _ & Ws & Cache).
unfold heap_ptr_at in Pt,Hh;rewrite Pt in Hh;injection Hh as <-.
destruct(cache_regions_fit s hp ws item Ws Cache base len Reg)as(_ & _ & Bound).
unfold contained_word in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Extra ev E l data cap L88 (proj1 Vec)(proj2(proj2 Vec))Small D ws item (proj1 Prefix) base len Reg).
unfold segment_apart in Extra;lia.
Qed.
End Qz20fc.

Module Qz20fd.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import BBCopy Qz1ef9 Qz1c09 Qz1682 Qz20b0 Qz20fa Qz20ae Qz20fc Qz20ad Qz20b4 Qz20f8 Qz20f7 Qz1f39 Qz8b7 Qz3 Qz17c Qzd7b Qz1a9 Qzd52 Qz1321 Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem log_storage_layout_step start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(log_layout_storage s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm
X After Prefix Lay Gap0 Live Ready)as(L & Gap & Rows & Storage).
destruct(copy_cells s ev Buf Arena (Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
pose proof(dispatch_counter_frame s t _ Ms Fetch (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0 & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a _ End;apply Keep;right;now left.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
exact(log_rows_post s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte J (conj St(conj Bs(conj Ts(conj (fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot))))))))). }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp top ws item C0 (proj1 Span) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
* intros base len a R W;apply Keep;right;right;exists base,len;auto.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte LK).
Qed.
End Qz20fd.

Module Qz20fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20b0 Qz20f9 Qz20f8 Qz2092 Qz3 Qz1c1f Qz189f Qz1a9 Qz1b4 Qz3d1 Qz127b Qz189a Qz18 Qz1da Qz1374 Qz2c Qz5d5 Qz5f7 Qz81 Qz54 Qz1981 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
End Qz20fe.

Module Qz20ff.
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
Import Qz8c3 Qzd65 Qzdef Qz1f1a Qz1f0d Qz1c13 Qz1f12 Qz1f38 Qz184c Qz1574 Qz1575 Qz1f11 Qz20f7 Qz182c Qz182d Qz184b Qz1c32 Qz1f19 Qz1f20 Qz1c46 Qz1861 Qz1c11 Qz1c0f Qz8b7 Qzd4 Qz3 Qz1385 Qz1 Qz150 Qz16a Qz1388 Qz1569 Qz1531 Qz184e Qz11ff Qzd52 Qz18 Qzdf7 Qz185f Qz1c4f Qzd5d Qz54 Qz5 Qz670 Qzc08 Qz1010 Qz8f2 Qz6ac Qz1530 Qz16da Qz6a5 Qzd60 Qz8c5 Qz8f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_mark_slab {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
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
assert(Keep:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
intros ptr Lp Up;apply(Keep (n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold withdrawal_block_regions;do 5 right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem storage_placed_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n pl+64<=w2n ws ->88<=w2n pl ->cache_placed c ws bs ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
cache_placed mid ws bs /\
has_word mid(strlit "addr")addr /\account_block_key mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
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
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
pose proof(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(cache_placed_slab c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(storage_mark_slab head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark a ltac:(lia) U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
exact(transaction_storage_block_key x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(account_block_key_frame_k z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark).
Qed.
End Qz20ff.
