From Candidate Require Import ProofBatch0122 ProofBatch0080 ProofBatch0089 ProofBatch0123 ProofBatch0059 ProofBatch0034 ProofBatch0088 ProofBatch0091 ProofBatch0006 ProofBatch0066 ProofBatch0026 ProofBatch0057 ProofBatch0014 ProofBatch0018 ProofBatch0007 ProofBatch0081 ProofBatch0023 ProofBatch0054 ProofBatch0028 ProofBatch0036 ProofBatch0000 ProofBatch0021 ProofBatch0022 ProofBatch0083 ProofBatch0039 ProofBatch0056 ProofBatch0003 ProofBatch0002 ProofBatch0120 ProofBatch0013 ProofBatch0063 ProofBatch0079 ProofBatch0109 ProofBatch0082 ProofBatch0062 ProofBatch0011 ProofBatch0073 ProofBatch0096 ProofBatch0033 ProofBatch0103 ProofBatch0046 ProofBatch0053 ProofBatch0045 ProofBatch0105 ProofBatch0108 ProofBatch0076 ProofBatch0019 ProofBatch0094 ProofBatch0110 ProofBatch0107 ProofBatch0084 ProofBatch0121 ProofBatch0035 ProofBatch0004 ProofBatch0077 ProofBatch0069 ProofBatch0061 ProofBatch0001 ProofBatch0024 ProofBatch0095 ProofBatch0097 ProofBatch0072 ProofBatch0032 ProofBatch0058 ProofBatch0099 ProofBatch0055 ProofBatch0085 ProofBatch0012 ProofBatch0100 ProofBatch0098 ProofBatch0040 ProofBatch0044 ProofBatch0113 ProofBatch0074 ProofBatch0119 ProofBatch0067 ProofBatch0009 ProofBatch0051 ProofBatch0043 ProofBatch0064 ProofBatch0010 ProofBatch0092 ProofBatch0102 ProofBatch0090 ProofBatch0093 ProofBatch0086 ProofBatch0060 ProofBatch0071 ProofBatch0118 ProofBatch0020 ProofBatch0117 ProofBatch0029 ProofBatch0087 ProofBatch0075 ProofBatch0078 ProofBatch0101 ProofBatch0115 ProofBatch0025 ProofBatch0070 ProofBatch0104 ProofBatch0068.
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
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz3080.
Import Qz2ff8 Qz2ffc Qz1a81 Qz1f55.
Import Qz305f.
Import Qz3063.
Import Qz2ffa Qz100d Qz44f Qz1ea2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1f55 Qzdb Qz455 Qz13d2 Qz34d Qzf47 Qz1c1 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qz39b Qz13c1 Qz45b Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz1c41 Qz60f Qzef9 Qz7e Qz50 Qz2ea4 Qz2ea6 Qz306c Qz3049 Qz304b Qz2ea3 Qz1a3 Qz5 Qz1d Qz1217 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition timed_exit_support {F}(start x y:state 64 F):=
forall child rec parent prev,
active_child x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->gas_cell x rec 8=panSem.Word prev ->frame_record child ->
forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached frame_iteration(dec_clock x)Qz34d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached Qz1d.entry_call start Qz34d.finish_body en /\message_support en child parent /\
forall sn post,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.


Lemma timed_support input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->timed_exit_support start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached Qz1d.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Hit.

assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(timed_entry_transport input ctxt s0 k (cut+1) head x ep en D Layout Late H Pre On Iter Route Edge)as(_ & Keys).
destruct Bx as(kid & rec & tail & root & stack & Ex & Rest).
destruct Ex as(_ & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as <-.
unfold active_child in Act1,Act;rewrite Act in Act1;injection Act1 as <-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(timed_ready_creation input ctxt s0 k (cut+1) en z result c D r Layout CurEn Rlo ltac:(lia) U P Hit Body
(N.le_trans _ _ _ Low Time) Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(timed_ready_fin input ctxt s0 k (cut+1) en c D Layout ltac:(lia) Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow (N.le_trans _ _ _ Low Time))). }
Qed.
End Qz3080.

Module Qz3081.
Import Qz1a81 Qz3080.
Import Qz305f.
Import Qz3063.
Import Qz2ffa Qz100d Qz44f Qz1ea2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1f55 Qzdb Qz455 Qz13d2 Qz34d Qzf47 Qz1c1 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qz39b Qz13c1 Qz45b Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz1c41 Qz60f Qzef9 Qz7e Qz50 Qz2ea4 Qz2ea6 Qz306c Qz3049 Qz304b Qz2ea3 Qz1a3 Qz5 Qz1d Qz1217 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition cleanup_packet_sites {F}(start x y:state 64 F) bs tx msg fence first:=
forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
full_packet x parent prev ->gas_cell y msg 32=gas_cell x msg 32 /\pop_paths x y child parent prev rest bs tx msg fence first.

Definition receipt_saved_output {F}(x:state 64 F):=
forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).

Definition receipt_exit_support {F}(start x y:state 64 F):=
forall child rec parent prev,
active_child x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->gas_cell x rec 8=panSem.Word prev ->frame_record child ->
forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached frame_iteration(dec_clock x)Qz34d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached Qz1d.entry_call start Qz34d.finish_body en /\message_support en child parent /\
forall sn post,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.

Definition cleanup_packet_rule (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first:=
forall x y j,Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->cleanup_packet_sites start x y bs tx msg fence first) ->
gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.

Lemma cleanup_packet_at input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->
(forall x,Qzf43.driver_prefix head x ->cut+1<=clock x ->guest_arenas x) ->
cleanup_packet_rule start head (cut+1) bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(receipt_pop_resume input ctxt s0 k cut head bs tx msg fence first x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev (or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
pose proof(timed_support input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites (getters_from_start input ctxt s0 k (cut+1) (clock y) D U P Low) (clears_from_start input ctxt s0 k D) Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target & Paths).
split;[exact Target|]. destruct Paths as[(Span & Pass)|
(u & z & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & Prefix & Suffix & Pass & End)].
- exact(pop_without_merge x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(pop_with_merge x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
Qed.
End Qz3081.

Module Qz3082.
Import Qz304e.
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
Import Qz1a59 Qz2931 Qz1bfe Qz1bf6 Qze5 Qz1b09 Qz2e3 Qz11fc Qz2ea6 Qz304d Qz304b Qz1b0a Qz5 Qz67b Qz1ad8 Qz162.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma catch_pop_span (x u z y:T) parent prev rest hp:
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
full_packet u parent prev ->heap_ptr_at u hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart) ->
pop_span x u z parent rest ->pop_tail z y parent prev ->
pop_span x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit (D & G & W & Park)(E & Grow & Heap & _).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _ (W q Q)).
destruct(active_cell_shape_hp u parent prev hp q (full_pair u parent prev Full) Fr Ptr Q)as[H|H].
+ apply Heap;left;lia.
+ apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _ (Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold contained_word in Cell;lia.
Qed.

Theorem catch_pop_paths (x z y:T) child rec parent prev rest bs tx msg fence first:
current_chain x child rec ((parent,prev)::rest) ->
packet_owner x bs tx msg fence first ->
frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
full_packet x parent prev ->pop_tail z y parent prev ->
pop_paths x z child parent prev rest bs tx msg fence first ->
pop_paths x y child parent prev rest bs tx msg fence first.
Proof.
intros C (owns & R & Seg) Fr Gap Low Room Before Effect Paths.
destruct R as(hp & _ & _ & _ & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len (Seg child rec _ C p r (or_intror(or_intror Old)) b len (or_introl Part)))as(_ & _ & Roof);lia. }
pose proof Effect as(_ & _ & _ & Pass).
destruct Paths as[(Span & Move)|(u & v & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & First & Last & Move & End)].
- left;split;[exact(catch_pop_span x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more & Ru & Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru) Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move
(preserve_reservations_trans v z y _ _ _ _ _ End (Pass bs tx msg fence first))))))))).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Lim & _).
destruct(success_heap_growth u v h M H Al Lim Call)as(k & P & _ & _ & Hi).
destruct First as(D & G & W & _).
pose proof(full_packet_frame x u parent prev Before D G W)as Full.
pose proof(returned_collection_full u v parent prev h child M Fr Gap (proj1(proj1 I)) Ch H Lim Al Full Call)as Returned.
exact(catch_pop_span x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End Qz3082.

Module Qz3083.
Import Qz2ea8 Qz1735.
Import Qz2e8d Qz22b1 Qz46.
Import Qz305f.
Import Qz3063.
Import Qz436.
Import Qz307f.
Import Qz3066 Qz2640.
Import Qz306e Qz1ace Qz9ec Qzd6b.
Import Qz3054 Qz2ea3.
Import Qz1b68 Qz96c Qz304c Qz96b Qz292c Qz292d Qz4b Qz1c51 Qz2cd Qz1a6b.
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
Import Qz1c53 Qz2751 Qz1a7d Qz2891 Qz1f55 Qzd62 Qzdb Qz454 Qz2049 Qz455 Qz18f8 Qz13d2 Qz13d6 Qz34d Qzf47 Qz1733 Qz1c1 Qz2c1 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qz45b Qz260 Qz4be Qzf Qz17 Qz13a3 Qz2c4 Qz2ff Qz1c41 Qzef9 Qz7e Qz50 Qz2ea6 Qz3078 Qz304d Qz307a Qz306c Qz3077 Qz3081 Qz3082 Qz304e Qz1b0a Qz5 Qz2cd Qz1b08 Qz189c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition cleanup_exit_sites {F}(x y:state 64 F) bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
full_packet x parent prev ->
forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->
parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first.

Theorem cleanup_from_exit (start x y:T) j bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
creation_journal_names x log ->mapped x ->banked_buffer_head start x ->packet_full_head start x ->
packet_owner x bs tx msg fence first ->receipt_packet_stack x msg ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
payment_key_stack bs tx msg fence first x ->
cleanup_exit_sites x y bs pl rows n bo arr tx log buf msg fence first ->
publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->cleanup_packet_sites start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support
child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Next)as(w & G & Pos & _);exists w;split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 M)Run Act Step)
as(mid & ep & en & At & Mid & Sel & Call & Route & Edge & Visit & End & Raw).
assert(Actual:exists result z,evaluate(Qz34d.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z /\
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)).
{ destruct Raw as[(rv & z & E0 & Eq & Time)|(exn & z & E0 & (h & u & _ & H & _ & Catch & U) & Time)].
- exists (panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists (Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result & z & BodyRun & Flow & Time & Exit).
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(nested_frame_geometry _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(nested_frame_geometry _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _ (dec_clock x) _ _ M Visit).
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn & LinksEn & Move & ChildEn & High & Transfer).
destruct Warm as(ev0 & rec0 & wa & wb & _ & _ & _ & (Ev0 & _) & Rt & _ & Child0).
unfold active_child in Ev0;rewrite A in Ev0;injection Ev0 as <-.
pose proof(Move (message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) Rt)as RtEn.
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets. }
assert(RootEn:pop_roots en bs tx msg fence first).
{ exists(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(full_packet_frame x en parent prev Before D0 G0 W0)as Packet.
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1 Full) Chain)as Bk.
pose proof(proj2(proj1(suspended_bank_exact x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->gas_cell en parent i=gas_cell x parent i).
{ intros i I;apply(proj1 High);change(w2n heap_limit)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:parent_push_fits en parent).
{ unfold parent_push_fits,cell_nat in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:return_log en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(log_slots x en parent prev _ (ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(epilogue_chain start x en child rec _ Bank Chain (executing_stack_floor _ _ _ Ex) High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h & u & H & Catch & U)].
- rewrite <-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Su:startup_stack u parent prev)by(change(startup_stack(state_frame u)parent prev);now rewrite <-U).
rewrite <-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(catch_observed h u parent prev Mh Fr Room Su Catch))). }
assert(Parent:memory x rec=panSem.Word parent /\gas_cell x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail & E0);injection E0 as <- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent & Previous).
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as Fc.
assert(Finish:finish_or_error(Some result))by(destruct Flow as[(rv & ->)|(exn & ->)];[exact Logic.I|reflexivity]).
assert(GetZ:publication_getters start (clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 (N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en (Some result) z At Mid Sel Call Route Edge Visit End BodyRun Finish Time (proj1 Ce))as(HitEn & Fields & Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_ & _ & _ & b & q & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & _ & _ & _ & Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_ & (hp & _ & _ & _ & Ptr & _ & Limit & _) & _).
pose proof(parked_output_state start x en child rec parent prev rest hp Bank Chain (Saved parent rec B Parent) Fr ltac:(lia) Ptr Limit High)as Parked.
pose proof(output_at_entry start x en child rec parent prev rest Bank Chain
(Saved parent rec B Parent)(executing_stack_floor _ _ _ Ex) Fr High)as Output.
assert(EntryKey:payment_saved_key bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(executing_stack_floor _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(nested_frame_geometry _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->gas_cell en rec i=gas_cell x rec i).
{ intros i Small;unfold gas_cell;apply(proj1 High);change(w2n heap_limit)with scratchStart.
destruct Fc as(_ & Roof & _);rewrite frame_slot_offset by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec (or_introl eq_refl) Tag pm Field)as(key & Cell & AboveKey & Held).
exists key;split;[|exact(conj AboveKey(created_key_keep x en bs tx msg fence first key Move Held))].
unfold gas_cell;rewrite(proj1 High);[exact Cell|change(w2n heap_limit)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->
parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ _ Links Geo Mid Call End _).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Same|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
+ rewrite(f_equal globals (eq_trans End (eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+ destruct(pop_restore_started e last W)as[->|(snap & cnt & _ & Name0 & Lt)].
* assert(Eq0:state_frame en=state_frame x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
* rewrite(f_equal globals (eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:pop_publication_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
destruct(pop_account_path en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)
Room Flow BodyRun Out Fc ltac:(lia) Parked Fields Fit Log Packet Resources RootEn
(ChildEn Fc Child0) (fun u=>switched_handles en u parent prev bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first RtEn LinksEn Addr)
(deposit_entry_packets x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets) High Transfer)
ltac:(intros post Pass L u Sw;
destruct(Pass (message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) RtEn)
as(more & Ru & Sub);
exact(switched_handles post u parent prev bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset post bs tx msg fence first _ more Ru Sub) L Addr Sw))
Restore Output
(publication_sites_account start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr
(creation_journal_reached frame_iteration (dec_clock x) _ en log (proj1 M) ltac:(split;reflexivity) Visit Jx)
Me Fc LinksEn Geo (ChildEn Fc Child0) (proj1 Resources) EntryKey Paths))as(v & (TargetV & Short) & Tail).
assert(Total:pop_tail v y parent prev).
{ refine(pop_tail_join v z y parent prev Tail _).
refine(catch_tail z y parent prev Fr ltac:(lia) Room _).
exact(pop_suffix_effect z y parent prev Mz Fr ltac:(lia) Room St Exit). }
split.
{ rewrite <-TargetEn,<-TargetV;unfold gas_cell;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
refine(catch_pop_paths x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia) Room Before
Total (transfer_pop_paths x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End Qz3083.

Module Qz3084.
Import Qz2972.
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
Import Qz1b12 Qz21c2 Qz29a3 Qz29a4 Qz21b6 Qz2830 Qz1a59 Qz284c Qz1f55 Qzdb Qz13d2 Qz13cd Qz1bf Qz1c5 Qz1c2 Qz1b09 Qz2e3 Qzd8a Qz1c9b Qz1f25 Qz2f7d Qz17 Qz13a3 Qz457 Qz1b00 Qz1c41 Qz2ea4 Qz1c99 Qz1b0a Qz5 Qz67b Qz2cd Qz2db Qz5f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Preserve relocated segments of the older frames and recover the child
   packet only if the active frame changes. *)
Definition launch_packet_sites {F}(s t:state 64 F) ev rec tail:=
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) /\
(exists l,bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l).

Lemma launch_receipt_order (s:S) frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r] rest IH];[exact(fun _=>Logic.I)|].
intros(_ & O & Sep);exact(conj(IH O)Sep).
Qed.

Theorem launch_packet_head (start x u:S) lower root stack ev rec tail pc bs tx msg fence first:
let a:=frame_call_state(before_selection(dec_clock x))pc in
let y:=leave_dispatch(dec_clock x)u pc in
mapped x ->guest_arenas x ->evaluate(frame_dispatch_call,a)=(None,u) ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_full_head start x bs tx msg fence first ->
preserves_regions a u bs tx msg fence first ->
(qbb a ev rec u \/child_publication start a a u ev rec tail lower) ->
banked_buffer_head start y ->receipt_order y ->
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~active_child u ev ->~packet_loss_shape u) ->
launch_packet_sites x y ev rec tail ->
packet_full_head start y.
Proof.
intros a y M (hp & fp & sp & (Hp & _) & _) Call C N ((Bank & X) & Res) Pass Route Next Ord Hot Empty (Heap & Parent).
destruct(X ev rec tail C)as((l & Inv) & Park).
assert(Obs:observed_equal x y ev rec)by(destruct Route as[((St & H) & _)|(H & _)];exact H).
pose proof(transport_spill_links x y ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(Move:preserves_regions x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns (preserve_reservations_frame x a bs tx msg fence first eq_refl owns R))as(more & T & Sub).
exists more;exact(conj(preserve_reservations_frame u y bs tx msg fence first eq_refl more T) Sub). }
destruct(launch_family x y root stack ev rec tail l bs tx msg fence first hp
(proj1(evaluate_invariants _ _ _ _ Call)) (dispatch_allocated a u M Call) N Hp Inv
(Res ev rec tail C) Move Heap Park Obs Hot)as((Fp & Tl & Sep) & Away & Held).
pose proof(banked_buffer_launch _ _ Next)as B.
destruct Route as[((((Et & Ct & _) & _) & _) & _) | (_ & _ & Capture & child & fresh & kind & m & Et & Ct & _ & _ & Below & NZ & Link & _)].
- destruct Parent as(lp & Place & Slot).
exact(proj1(reserved_pushed_head start y ev rec tail lp bs tx msg fence first B
(conj Et(conj Ct Sp)) Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~active_child u ev).
{ unfold active_child in Et|-*;intro E;rewrite Et in E;injection E as <-.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia. }
destruct(Capture Diff fresh Ct)as(_ & _ & Ready).
destruct(published_child_packet y child fresh (mapped_preserved _ _ _ _ Call M)
(ready_operand_data u y child fresh eq_refl (Ready child Et)))as(Full & lc & Place & Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:current_chain y child fresh ((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(tail_full_push y ev rec tail Fp Tl)as All.
refine(proj1(reserved_pushed_head start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All
(ordered_active_sep y child fresh _ (launch_receipt_order y _ (Ord _ _ _ Ct0)) Full All) Place Slot
(conj Parent(conj Sep Away)))).
destruct Held as(owns & T & Kept);exists owns;split;[exact T|].
intros p r [Pair|I] b len Rel.
+ injection Pair as <- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+ exact(Kept p r I b len Rel).
Qed.

Lemma publication_fresh (start a u:S) ev rec tail lower:
mapped u ->(qbb a ev rec u \/child_publication start a a u ev rec tail lower) ->
~active_child u ev ->~packet_loss_shape u.
Proof.
intros M [(((Act & _) & _) & _)|(_ & _ & Capture & child & fresh & kind & msg & Act & Cur & _)] Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_ & _ & Ready).
destruct(Ready child Act)as(_ & _ & Seed).
exact(proj2(Seed u M eq_refl)).
Qed.
End Qz3084.

Module Qz3085.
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
Import Qz2738 Qz284d Qzdb Qz3 Qz1 Qz2df Qz13d6 Qz1b19 Qz1bf Qz46 Qz2b2 Qze5 Qz1b09 Qz2e3 Qzd8a Qz473 Qz17 Qz90 Qz1b00 Qz1b10 Qz10 Qz1b13 Qz7e Qz50 Qz3084 Qz2ea6 Qz45c Qz1b0a Qz1919 Qz5 Qz1cd2 Qzc Qzed0 Qz162 Qz4b Qz64.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition launch_handler_fields {F}(a z:state 64 F) ev rec tail:=
launch_packet_sites a z ev rec tail /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory z p=memory a p).

Definition launch_handler_sites {F} op main (start a:state 64 F) ev rec tail:=
(forall h y r,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_handler_fields a y ev rec tail) /\
(forall h y exn,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
active_child y ev /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word y /\launch_handler_fields a y ev rec tail).

Theorem launch_handler_dispatch op main(start a out:S) ev rec tail hp:
packet_state a ev rec tail ->heap_ptr_at a hp ->scratchStart<=w2n rec ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment a p b len ->
w2n b+len<=scratchStart) ->
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
launch_handler_sites op main start a ev rec tail ->
evaluate(frame_dispatch_call,a)=(None,out) ->launch_handler_fields a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap (Success & Failed) Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(handler_return_gen main start en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(launch_handler_fields a (state_frame z) ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(handler_exception_gen main start en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:active_child (state_frame z) ev /\
FLOOKUP(globals(state_frame z))(strlit "cur_cont")=Some(ValWord rec) /\
empty_word(state_frame z) /\launch_handler_fields a (state_frame z) ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez & Cz & Bz & (Heap & l & Pl & Slot) & Keep).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(launch_handler_fields a (state_frame out) ev rec tail).
rewrite End;split.
+ split.
* intros p r I b len D q Inside.
change(memory u q=memory a q);rewrite <-(Heap p r I b len D q Inside).
apply Words;destruct Inside as(_ & Inside);specialize(Bounds p r I b len D).
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
split.
-- intros i OffsetIn Alias;subst q;cbn[List.In]in OffsetIn;rewrite frame_slot_offset in Inside by(change(dimword 64)with 18446744073709551616;intuition lia);lia.
-- intro Alias;subst q;rewrite frame_slot_offset in Inside by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(packet_placement u ev rec).
assert(Same:forall i,List.In i [8;88;232] ->gas_cell u ev i=gas_cell z ev i).
{ intros i I;unfold gas_cell;apply Words;split.
- intros off Off SameAddr;apply offset_equal in SameAddr;change(dimword 64)with 18446744073709551616 in *;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+ intros p Own High;rewrite <-(Keep p Own High);apply Words.
exact(cell_handler_outside a ev rec hp p (full_pair a ev rec (proj1 Pack)) Fe Hp Low Own).
Qed.

Lemma owned_launch_fields op main (start a u:S) ev rec tail l bs tx msg fence first:
current_chain a ev rec tail ->xinv ev rec tail l a ->packet_owner a bs tx msg fence first ->
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
launch_handler_sites op main start a ev rec tail ->
evaluate(frame_dispatch_call,a)=(None,u) ->launch_handler_fields a u ev rec tail.
Proof.
intros C (Exec & Pack & _) (owns & R & Seg) Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp & _ & _ & _ & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
refine(launch_handler_dispatch op main start a u ev rec tail hp Pack H (executing_stack_floor a ev rec Exec)
_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n heap_limit)with scratchStart in Limit.
exact(N.le_trans _ _ _ (proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D))))) Limit).
Qed.
End Qz3085.

Module Qz3086.
Import Qz2fb0 Qz2fac Qz96b Qz2ef0 Qz2faf Qz285d Qz1569.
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

Import Qzf0a Qz3 Qz2f20 Qz13ce Qz1bf Qze5 Qz2bf Qz473 Qz113c Qz22 Qz2f21 Qz2072 Qz2edb Qz1f24 Qz17 Qz971 Qz2ff Qz60f Qz31f Qz7e Qz461 Qz50 Qz51 Qz3085 Qz255 Qz1a3 Qzd6c Qz5 Qz1d Qz1197 Qz2077 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition quiet_packet_fields {F} op (a:state 64 F) ev rec tail:=
forall h y result,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(result,y) ->
( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->
launch_handler_fields a y ev rec tail.

Lemma quiet_packet_handler tail input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
((forall e pre,reached frame_dispatch_call a(function_body(opcode_decl op))e ->state_frame e=state_frame a ->
evaluate(started_prefix(function_body(opcode_decl op)),e)=(None,pre) ->parent_push_fits pre ev) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
preserves_invocation(started_prefix(function_body(opcode_decl op)))h(rjbL h ev rec)site name args) ->
quiet_packet_fields op a ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1d.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(warm_inv_anch input ctxt s0 k lower a u e e ev rec started_mark(function_body f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1d.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_room input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0 (Ix0 & Fits0) En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(warm_inv_fits _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0))) En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:quiet_packet_fields op a ev rec tail).
{ apply Finish.
2:{ intros h At Eq.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
exact(WWcb h _ Kind At (reached_trans _ _ _ _ _ _ Site At) Eq). }
intros e pre Rl Feq Pre.
set(f0:=opcode_decl op)in *.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(WRcb e f0 Kind Rl Root Feq)as Rooms.
assert(Ie:rjbL e ev rec e).
{ assert(MG:memory_globals e=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Feq);
split;[exact(conj(executing_stack_data a e ev rec MG Ex)(fun q _=>eq_refl))|];
split;[exact(buffer_data_transfer a e ev MG Pb)|];
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(quiet_light_room e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At (Ix & Fits) Enter InnerBody Fl.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(light_extend start x z e site' ev rec args p ls rt r (proj1 M) Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(fits_extend start x z site' ev rec args p ls rt r (proj1 M) Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix)) Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
assert(MG:memory_globals h=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(launch_throw_light start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)
Fr Gap(WWcb h _ Kind At Root Eq)(executing_stack_data a h ev rec MG Ex)
(buffer_data_transfer a h ev MG Pb)Ah Run)as((((V & C & E & _) & _) & _) & _).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End Qz3086.

Module Qz3087.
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

Import Qz21c5 Qz2859 Qz2248 Qz3 Qz2da Qz1b19 Qz1bf Qze5 Qz473 Qz1bed Qz45f Qz946 Qz13a3 Qz90 Qz60f Qz7e Qz50 Qz3086 Qz255 Qz96b Qz1b0a Qz1a3 Qz5 Qz67b Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.

Definition quiet_cells {F}(s pre:state 64 F) ev:=
forall rec a,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
handler_outside ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).

(* The placement conclusion of frozen_quiet is independent of every table
   parameter. Instantiate the optional table observers with an empty domain.
   All three observers require disjoint bs and tx records. Real heap data
   is handled separately, using the real relocated segments below. *)
Lemma quiet_cells_only (s pre:S) ev:
quiet_cells s pre ev ->
quiet_prefix_ok s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
Proof.
intros Keep.
assert(Diff:~(w2n ev+80<=w2n ev))by lia.
split.
- intros rec a Fr Gap Cl Hand Cell;split;[|exact(Keep rec a Fr Gap Cl Hand Cell)].
intros owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);contradiction.
- split.
+ intros L (_ & (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & Bad & _) & _) & _);contradiction.
+ intros ws item kb (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Bad & _) & _);contradiction.
Qed.

Definition quiet_watches {F} op (a:state 64 F) ev (rec:word 64) tail:=
let body:=function_body(opcode_decl op) in
(forall h,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
forall pre rr,evaluate(started_prefix body,h)=(rr,pre) ->launch_flow rr ->
quiet_cells a pre ev) /\
(forall h y r,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,relocated_segment a p b len ->
forall x,contained_word b len x ->memory y x=memory a x).

Lemma quiet_packet_from_cells input ctxt s0 k lower (a u:S) op ev rec root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
guest_arenas a ->
(forall e pre,reached frame_dispatch_call a(function_body(opcode_decl op))e ->state_frame e=state_frame a ->
evaluate(started_prefix(function_body(opcode_decl op)),e)=(None,pre) ->parent_push_fits pre ev) ->
quiet_watches op a ev rec tail ->
quiet_packet_fields op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X (hp & fp & sp & (Hp & _) & _ & Hi & _) Room (Prefix & Heap) h y r At Eq Eval Flow.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(frozen_quiet input ctxt s0 k lower a h y (opcode_decl op) r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P
(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) Kind Nest X Hp Hi
(fun pre rr E L=>quiet_cells_only a pre ev(Prefix h At Eq pre rr E L))
(fun pre E=>Room h pre At Eq E) Eval Flow)
as((Place & _) & Frozen & _).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End Qz3087.

Module Qz3088.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2857 Qz29a7 Qz2244 Qz2858 Qz1b19 Qz13a3 Qz90 Qz3085 Qz3087 Qz1b90 Qz5 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma prefix_packet_fields (s t:S) ev rec root stack tail l bs tx msg fence first:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->guest_arenas s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
quiet_cells s t ev ->packet_reservations s t bs tx msg fence first (fun _ _=>True) ->
launch_handler_fields s t ev rec tail.
Proof.
intros Nest X (hp & fp & sp & (Hp & _) & _ & Hi & _) (owns & R & Chain) Cells Pass.
pose proof(quiet_cells_only s t ev Cells)as Pre.
destruct(frozen_rejection s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre (rejection_tail_same t ev))as(Keep & _).
pose proof(rejected_placement s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre (rejection_tail_same t ev))as(Place & _).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own & Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End Qz3088.

Module Qz3089.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2345 Qz29a7 Qz1a59 Qz16f4 Qz436 Qz1ccc Qz11fa Qzd6c Qz5 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma fresh_output_packet sel (x z:S) hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n sponge_frontier<=w2n bs ->
fresh_output x z hp stop ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h & old & fresh & warm & L).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs") ltac:(discriminate))as BG.
pose proof(G(strlit "ts") ltac:(discriminate))as TG.
pose proof(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(heap_fold x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_ & _ & Top).
apply(fresh_low _ _ _ _ Out);unfold contained_word in Cell;lia.
Qed.
End Qz3089.

Module Qz308a.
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
Import Qz21c2 Qz2378 Qz21c5 Qz2345 Qz2364 Qz29a7 Qz2363 Qz235f Qz2322 Qz2f18 Qz16f4 Qz436 Qze5 Qz113c Qz1192 Qz400 Qz11fb Qz1ccc Qz11fa Qz17 Qz2ff Qz3089 Qz5 Qz162 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fresh_lookup_packet sel (x z:S) hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n sponge_frontier<=w2n bs ->
fresh_output x z hp stop ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations x z bs tx msg fence first sel.
Proof.
intros Floor Out (RM & Cache & Idx).
split;[|exact(fresh_output_packet sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h & old & fresh & warm & L).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs") ltac:(discriminate))as BG.
pose proof(G(strlit "ts") ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(layout_message_indexes x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P (proj1 Span) Cache Idx D B Keep).
Qed.

Section Packet.
Context (e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition create_watch builder (x:S):=
(((copy_watch e x ev ev ev ev ev ev rec watch /\
(lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e x bs tx msg fence first sel)) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words e x rec).

Lemma create_pair_watch builder second early:
w2n rec<=w2n watch ->mapped e ->keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_cut early second)e(create_watch builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(heap_next hp size)).
{ destruct I as((((_ & Cell) & Ix & Pack) & Buf & Ga) & Words).
destruct(fresh_stack x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
destruct(fresh_lookup_packet sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz & Step).
assert(Empty:Qz21c2.preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(packet_reservations_trans e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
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
End Qz308a.

Module Qz308b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz223a Qz1918 Qzdb Qz3 Qz1569 Qz2da Qzf95 Qz46 Qze5 Qz2bf Qz113c Qz1bb9 Qz45b Qz1bed Qz45f Qz17 Qz971 Qz1c0b Qz2ff Qz31f Qz7e Qz461 Qz50 Qz51 Qz3087 Qz255 Qz5 Qz1d Qz1197 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition scratch_watch (o:S) ev rec q (x:S):=
cellP x ev rec q(memory o q) /\placed_frame_buffer x ev /\guest_arenas x.

Lemma expand_scratch_watch (start x z o:S) site ev rec args p ls rt r q:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->scratch_watch o ev rec q x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
scratch_watch o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap (_ & _ & Rx & N32 & N40)((Sx & Bank & Cell) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Hz q Rx N32 N40)Cell)]].
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.

Lemma setup_cells (start o e pre:S) f ev r:
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
mapped start ->reached Qz1d.entry_call start(function_body f)e ->state_frame e=state_frame o ->
placed_frame_buffer o ev ->guest_arenas o ->
(forall rec q,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
handler_outside ev rec q ->cellP o ev rec q(memory o q) ->
forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
preserves_invocation(started_prefix(function_body f))e(scratch_watch o ev rec q)site name args) ->
evaluate(started_prefix(function_body f),e)=(r,pre) ->launch_flow r ->quiet_cells o pre ev.
Proof.
intros Kind M Site Eq Buf Arena Writers Run Flow rec q Fr Gap Clear Hand C.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(MG:memory_globals e=memory_globals o)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ae:guest_arenas e).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals o);exact Arena. }
assert(Empty:forall y:S,Qz21c2.preserves_regions o y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(proj2(proj1(proj1(setup_prefix_watch o ev ev ev ev ev ev rec q Fr Gap Clear Hand
(fun _=>True)(fun _ _ _ _=>Logic.I)e pre f r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At (((_ & Cell) & _) & B & A) Enter Eval Good.
assert(Keep:scratch_watch o ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
exact(expand_scratch_watch start x z o site' ev rec args p ls rt out q (proj1 M)Root H
(path_mapped _ _ _ _ Me At)Fr Gap Clear(conj Cell(conj B A))Enter Eval Good).
- exact(Writers rec q Fr Gap Clear Hand C site name args W Ne Here x p ls rt out z At
(conj Cell(conj B A))Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data o e ev rec q _ MG C))Logic.I)
(conj(buffer_data_transfer o e ev MG Buf)Ae)).
Qed.
End Qz308b.

Module Qz308c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz29ae Qz29a7 Qz2322 Qz1918 Qzdb Qz2f11 Qzf95 Qz46 Qze5 Qz1bb9 Qz45b Qz1f24 Qz17 Qz1c0b Qz2f0a Qz31f Qz7e Qz308a Qz308b Qz5 Qz1d Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma expansion_record (start x z:S) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap ((Sx & _) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
intros i Le;unfold gas_cell;apply Hz;
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;
try (intro Alias;apply(f_equal (@w2n 64))in Alias);
first [rewrite !frame_slot_offset in Alias by(change(dimword 64)with 18446744073709551616;lia)|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)];lia.
Qed.

Lemma expand_create_watch sel (start e x z:S) site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear ((((_ & Cell) & Ix & Pack) & Buf & Ga) & Words) Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(expand_scratch_watch start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga)) Enter Body Fl)as(Cz & Bz & Az).
pose proof(expansion_record start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(expand_cells start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as((D & B & Keys & Writes) & _).
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj _ _))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
- pose proof(proj1(proj1(proj1 Cell)))as Ex.
pose proof(proj1(proj1(proj1 Cz)))as Ez.
exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj Ex Ix)Keys (eq_trans Ez(eq_sym Ex)) D B(fun a A=>Writes a(or_introl A)))).
- exact(packet_reservations_trans e x z _ _ _ _ _ sel Pack (launch_expand_packet sel start x z ev rec site args p ls rt r bs tx msg fence first
Cs Root Here Mx Fr Gap (proj1 Cell) Buf Ga Enter Body Fl)).
Qed.
End Qz308c.

Module Qz308d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz2324 Qz29a7 Qz242d Qzdb Qz3 Qz2f12 Qz2f15 Qz2f17 Qz2f1b Qze7e Qz436 Qz1bf Qz46 Qze5 Qz1192 Qz1cab Qz1f24 Qz1f2a Qz17 Qzdfe Qz2ff Qz2ee1 Qz60f Qz31f Qz7e Qz461 Qz308a Qz3014 Qz1a3 Qz5 Qz1d6a Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_getter_watch sel q input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order (Ie & (Idx & Target) & _) Level Here x p ls rt r z At ((((_ & Cell) & Index & Pack) & Buf & Ga) & Words) Enter Body Fl.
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
destruct(creator_getter_cells input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass & Post & Cells & Linked).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into (proj1 Ic) key Phase Addr Sp ltac:(lia) ltac:(lia) U P Body Time). }
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct Iz as((Sz & _) & Bz & Az).
refine(conj(conj(conj(conj Empty (conj Sz(conj _ (eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell) base cap E F).
- refine(packet_reservations_trans e x z _ _ _ _ _ sel Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ sel (packet_reservations_frame x c _ _ _ _ _ sel eq_refl) _).
exact(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key (readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic))) Addr Ic).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qz308d.

Module Qz308e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz2324 Qz225d Qz29ab Qz2316 Qz29a7 Qz235f Qz2322 Qz21c6 Qz21c7 Qz2f1b Qz1569 Qz2da Qz436 Qz1bf Qze5 Qz1192 Qz1bed Qz400 Qz1cab Qz45f Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz308c Qz308d Qz308a Qz3087 Qz1a3 Qz5 Qz1d Qz2f3f Qz64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_setup_watch sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e x bs tx msg fence first sel).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 (Ix & Lx);split.
- exact(indexes_operand x z _ _ _ _ _ _ _ _ _ _ _ _ (proj1 D0) Ix).
- exact(packet_reservations_trans e x z _ _ _ _ _ sel Lx
(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0)))). }
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(create_pair_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(expand_create_watch sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder
C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(creation_getter_watch sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Ix(packet_reservations_frame e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma creation_setup_packet sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
quiet_cells e pre ev /\record_words e pre rec /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(creation_setup_watch sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(creation_site e ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qz64.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Watch _ Cls Hand Cell)as(((_ & Result) & _) & Words).
exact(conj Words Result).
Qed.
End Qz308e.

Module Qz308f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2324 Qz29a7 Qz242d Qz2322 Qz2f1b Qz437 Qz1b19 Qz436 Qz1bf Qz113c Qz22 Qz1192 Qz1c94 Qz400 Qz45f Qz2ed3 Qz2edb Qz1f24 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz3088 Qz1bed Qz3087 Qz308e Qz3085 Qz1b90 Qz1a3 Qz5 Qz1d Qz2f3f Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_packet_prefix_at root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_handler_fields a pre ev rec tail /\quiet_cells a pre ev /\record_words e pre rec /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations a pre bs tx msg fence first (fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target Chain pre r Run Flow.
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
destruct(creation_setup_packet (fun _ _=>True) input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells & Words & Index & Pack).
assert(Q:quiet_cells a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal (@memory 64 _) Ea).
rewrite <-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _ (f_equal (@memory_globals HostMemory.HostMemory) Ea) Cell). }
pose proof(packet_reservations_trans a e pre _ _ _ _ _ _ (packet_reservations_frame a e _ _ _ _ _ _ Ea) Pack)as Pass.
exact(conj(prefix_packet_fields a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass)
(conj Q(conj Words(conj Index Pass)))).
Qed.
End Qz308f.

Module Qz3090.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3087 Qz2324 Qz235d Qz29a7 Qz242d Qz2322 Qz3 Qz1cad Qz13ce Qz1b19 Qz1bf Qz473 Qz113c Qz22 Qz1192 Qz45b Qz1cab Qz2edb Qz191 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz308f Qz2fd1 Qz2fcf Qz3085 Qz1b90 Qz1a3 Qz5 Qz1d Qz2f3f Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Definition create_after_setup (a e t:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:Prop:=
forall pre caller ls rt mid,
evaluate(creation_prefix d,e)=(None,pre) ->memory_globals pre=memory_globals caller ->
caller_path create_mark (creation_binding d) caller (creation_handler d) e ->
Qz7e.entry_call caller(strlit "generic_create")(creation_args d)gc_body ls rt ->
reached(creation_handler d)e gc_body(set_locals ls(dec_clock caller)) ->
creation_outcome caller(set_locals ls(dec_clock caller))mid t r ->
launch_handler_fields a pre ev rec tail ->quiet_cells a pre ev ->record_words e pre rec ->
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations a pre bs tx msg fence first (fun _ _=>True) ->
launch_handler_fields a t ev rec tail.

Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first builder d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
create_after_setup a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r ->
launch_handler_fields a t ev rec tail /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->executing_stack_state t ev rec).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow After.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
split.
2:{ intros ex Eq;subst r.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(creation_op_parent input ctxt s0 k lower a u e t d ev rec _ D U P Site Handler Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St & _) & _) & _)|((v & Bad) & _)];[exact St|discriminate Bad]. }
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- exact(proj1(Prefix t _ Early eq_refl)).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Index & Pack).
exact(After pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Index Pack).
Qed.

Lemma creation_packet_handler root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
(forall d e t r,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
create_after_setup a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
unfold launch_handler_sites;rewrite Decl.
assert(Exit:forall e t r,reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
launch_handler_fields a t ev rec tail /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->executing_stack_state t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
exact(creation_packet_exit root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first builder d r
D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain ContextE Run Flow
(After d e t r Kind At Eq ContextE Run Flow)). }
split.
- intros h y v At Eq Run;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run.
destruct(Exit h y _ At Eq Run eq_refl)as(Fields & Stack).
destruct(Stack ex eq_refl)as((V & C & E & _) & _).
exact(conj V(conj C(conj E Fields))).
Qed.
End Qz3090.

Module Qz3091.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz2f9 Qz21c4 Qz21c5 Qz232b Qz29a7 Qz2447 Qz242d Qz2322 Qzdb Qz3 Qz1cad Qz2ee8 Qz2f15 Qz2f43 Qz2f47 Qze7e Qz2da Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz248 Qzd8a Qz1c32 Qz1192 Qz1bed Qz1f25 Qz1f2a Qz17 Qzdfe Qz2ff Qz2f0b Qz2f0f Qz2ee1 Qz60f Qz31f Qz7e Qz3014 Qz1233 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Definition creation_cells (a x:S) ev:=
forall rec q,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
handler_outside ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
cellP a ev rec q(memory a q) ->cellP x ev rec q(memory a q).

Definition creation_live (a e o:S) ev rec bs pl rows n bo arr tx log builder msg fence first (x:S):=
qbb o ev rec x /\creation_cells a x ev /\record_words e x rec /\
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations a x bs tx msg fence first (fun _ _=>True).

Lemma creation_above (a e o x z:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->qbb o ev rec z ->
(forall q,w2n rec<=w2n q ->memory z q=memory x q) ->
creation_cells a x ev ->record_words e x rec ->
creation_cells a z ev /\record_words e z rec.
Proof.
intros Fr Gap Ix Iz High Quiet Words.
split.
- intros rec' q Fr0 G Cl Hand Away C.
pose proof(Quiet rec' q Fr0 G Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
refine(conj(proj1(proj1 Iz))(conj _ (eq_trans(High q (proj1(proj2(proj2 Cl))))(proj2(proj2 Cell))))).
assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell) base cap E F).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma creation_sender_live input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(Ix0 & Quiet & Words & Index & Pack) Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(direct_get_account input ctxt s0 k lower a u h o ev rec gc_m1 gc_body site args
Decl U P Site R DRun Low M Fr Gap Here (sender_runtime h M _) x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Index))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res. }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_ & Post & _).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Sp ltac:(lia) ltac:(lia) U P Body Lz). }
destruct(creation_above a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
exact(receipt_getter_packet (fun _ _=>True) input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic).
Qed.
End Qz3091.

Module Qz3092.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2f40 Qz2ed3 Qz1b12 Qz21c5 Qz2324 Qz235d Qz29ab Qz2316 Qz29a7 Qz2322 Qz21c6 Qzdb Qz1 Qz1cad Qz1cae Qz1b19 Qz1c39 Qz1192 Qz45b Qz1bed Qz1ca6 Qz1cab Qz45f Qz191 Qz17 Qz13a3 Qz2ff Qz7e Qz50 Qz51 Qz3090 Qz3085 Qz3084 Qz3088 Qz3087 Qz1b90 Qz5 Qz2f3f Qz5f Qz64.
Import Qz3091 Qz284f Qz223e Qz223c Qz2858 Qz1c32.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_fields_frame (a mid t:S) ev rec tail:
state_frame t=state_frame mid ->launch_handler_fields a mid ev rec tail ->launch_handler_fields a t ev rec tail.
Proof.
intros E;unfold launch_handler_fields,launch_packet_sites,bank_placement,gas_cell.
now rewrite(f_equal memory E:memory t=memory mid).
Qed.

Lemma creation_packet_fields (s t:S) ev rec root stack tail l bs tx msg fence first:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->guest_arenas s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
creation_cells s t ev ->packet_reservations s t bs tx msg fence first (fun _ _=>True) ->
launch_handler_fields s t ev rec tail.
Proof.
intros Nest X (hp & fp & sp & (Hp & _) & _ & Hi & _) (owns & R & Chain) Cells Pass.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Keep:frozen_launch s t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x Nest X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi x Own High)as(_ & Hand & _).
exact(proj2(proj2(Cells rec x Fr Gap Cls Hand Away Cell))). }
pose proof(watched_placement s t ev rec tail l Fr Gap X (fun x=>Cells rec x Fr Gap) Keep)as(Place & _).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own & Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.

Lemma creation_local_tail root stack tail l (a mid post w:S) ev rec bs tx msg fence first r:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_cells a mid ev ->packet_reservations a mid bs tx msg fence first (fun _ _=>True) ->
state_frame post=state_frame mid ->mapped post ->
evaluate(Qz1c39.after_started,post)=(r,w) ->launch_flow r ->
launch_handler_fields a w ev rec tail.
Proof.
intros Nest X Arena Chain Quiet Pass E M Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Q:creation_cells a post ev).
{ intros z q F G Cl H Away C.
exact(cellP_data mid post _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) E)(Quiet z q F G Cl H Away C)). }
apply(creation_packet_fields a w ev rec root stack tail l bs tx msg fence first Nest X Arena Chain).
- intros z q F G Cl H Away C.
exact(phrase_cell _ post w ev z 1 _ q _ started_tail_checked M F G (proj1 Cl)(Q z q F G Cl H Away C)Run Flow).
- destruct(creation_site a ev rec 112 Fr Gap(proj1 X)eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qz64.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qz64.offset_equal in E0;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;intuition lia. }
pose proof(proj1(proj1(Q rec _ Fr Gap Cls Hand Away Cell)))as St.
refine(packet_reservations_trans a mid w _ _ _ _ _ _ Pass _).
refine(packet_reservations_trans mid post w _ _ _ _ _ _ (packet_reservations_frame mid post _ _ _ _ _ _ E) _).
exact(refund_reservations post w _ _ _ _ _ _ (refund_stack _ post w ev rec 1 _ started_tail_checked M Fr St Run Flow)).
Qed.

Definition creation_result_fields (a mid:S) ev rec tail bs tx msg fence first (rr:option(result 64)):Prop:=
(creation_cells a mid ev /\packet_reservations a mid bs tx msg fence first (fun _ _=>True)) \/
((rr=Some(panSem.Return(ValWord(n2w 1))) \/ (exists ex,rr=Some(Exception(strlit "EvmErr")ex))) /\
launch_handler_fields a mid ev rec tail).

Definition create_body_fields (a e:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder:Prop:=
forall en mid rr,
reached(creation_handler d)e gc_body en ->
evaluate(gc_body,en)=(rr,mid) ->finish_or_error rr ->
quiet_cells a en ev ->record_words e en rec ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations a en bs tx msg fence first (fun _ _=>True) ->
creation_result_fields a mid ev rec tail bs tx msg fence first rr.

Lemma creation_after_body root stack l (a e t:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->mapped e ->finish_or_error r ->
create_body_fields a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder ->
create_after_setup a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r.
Proof.
intros Nest X Arena Chain Me Flow Body pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Ix Pass.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:quiet_cells a en ev).
{ intros c q Fr Gap Cl Hand Cell.
exact(cellP_data pre en _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) Eq)(Cells c q Fr Gap Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(packet_reservations_trans a pre en _ _ _ _ _ _ Pass (packet_reservations_frame pre en _ _ _ _ _ _ Eq))as Pn.
clear Eq.
pose proof(fun rr Call F=>Body en mid rr At Call F C W Index Pn)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- apply(creation_fields_frame a mid t ev rec tail Back).
destruct(Step _ Throw eq_refl)as[(Q & P)|(_ & Result)];[|exact Result].
exact(creation_packet_fields a mid ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q P).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1cae.frame_set_var mid _ val _).
apply(creation_fields_frame a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q & P)|([Eq|(ex & Eq)] & Result)].
+ assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
exact(creation_local_tail root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+ injection Eq as E;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
refine(creation_fields_frame a mid w ev rec tail _ Result). rewrite(Qz1c39.started_skip post w ret Hs Tail). exact F.
+ discriminate Eq.
Qed.
End Qz3092.

Module Qz3093.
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
Import Qz22b1 Qz242d Qzdb Qz1 Qz436 Qz1192 Qz2f87 Qz5 Qz1181 Qz162.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_tables_at_live (w:S) bs pl rows n bo arr tx log builder msg fence first:
launch_for w msg ->lookup_indexes w bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables w bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\
exists m ca sender sp fp,has_word w(strlit "cm")m /\
gas_cell w m 32=panSem.Word ca /\created_key w bs tx msg fence first ca /\
gas_cell w m 16=panSem.Word sender /\readable_key bs tx msg fence first w sender /\
has_word w(strlit "child_mark")sp /\has_word w(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros(b & pl0 & rows0 & n0 & bo0 & arr0 & t & log0 & builder0 & f & i & m & ca & sender & sp & fp &
(R0 & _ & Fields & Links) & _ & Floor & Cm & Addr & K & Snd & Key & Rest) (R & _ & Reads).
pose proof R as(hp & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fence & Msg & Bound & B & T & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & T0 & _).
rewrite B in B0;injection B0 as <-;rewrite T in T0;injection T0 as <-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
assert(Move:forall k,created_key w bs tx msg f i k ->created_key w bs tx msg fence first k).
{ intros k (Al & Low & X & (h & old & fresh & warm & P & A & L & G & _ & _ & _ & _ & Tail) & Own).
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))). }
exists m,ca,sender,sp,fp.
refine(conj Cm(conj Addr(conj(Move ca K)(conj Snd(conj _ Rest))))).
destruct Key as[L|H];[now left|right;exact(Move sender H)].
Qed.
End Qz3093.

Module Qz3094.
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
Import Qz2279 Qz22b1 Qz24c1 Qz2401 Qz2404 Qz2420 Qz23f2 Qz29a7 Qz242d Qz2222 Qz1a59 Qzd59 Qz3 Qz1eb6 Qz1 Qz2edf Qz436 Qz1bf Qz22 Qz1176 Qz1192 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qzefa Qz3014 Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz6b0 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma indexed_transfer_lookup {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & Read & Floor & Links) (_ & Gap).
refine(conj R(conj _ Read)).
destruct R as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh _ Tx Member)as(pre & item & post & ListEq & (Slot & Size & _)).
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Links _ Member)as(h & row & H & Cell & Tr).
pose proof(proj2 Slot)as Field.
rewrite Field in Cell;injection Cell as Eq.
pose proof(Floor _ _ Member Field)as Bound.
pose proof(reusable_address_unique s hp h item row (proj1(proj1 Group item It))(proj1 Tr)Eq)as Same;subst row.
exists hp,item;refine(conj Ptr(conj Slot(conj(conj (proj1(proj1 Group item It))(proj2 Tr))(conj Size _)))).
lia.
Qed.

Theorem nonce_commit_relocation input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
relocation_step en t bs tx msg fence first.
Proof.
intros D start Site Path (R & Ix & Fields & Links) J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:separated_account_commit_key tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem indexed_nonce_packet input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1d.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
packet_reservations s t bs tx msg fence first (fun _ _=>True).
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(proj1(dispatch_table_bounds input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd (proj1 I) J))as Order.
pose proof(indexed_transfer_lookup s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\packet_reservations s z bs tx msg fence first (fun _ _=>True)).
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
- refine(packet_reservations_trans s g z _ _ _ _ _ _ (packet_reservations_frame s g _ _ _ _ _ _ E) _).
exact(receipt_getter_packet (fun _ _=>True) input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia) Floor ca (readable_key_reads bs tx msg fence first g ca Kg (proj1(proj2 L))) Arg
(lookup_indexes_data s g _ _ _ _ _ _ _ _ _ _ _ _ IxS (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(nonce_commit_relocation input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Move.
refine(packet_reservations_trans s z t _ _ _ _ _ _ Rz _).
pose proof(relocation_trans z u t _ _ _ _ _ (relocation_heap z u _ _ _ _ _ hp top Frame)
(relocation_trans u last t _ _ _ _ _ Move (relocation_frame last t _ _ _ _ _ End)))as Tail.
intros X Rx;destruct(Tail X Rx)as(Rt & Fix0);split;[exact Rt|].
intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell).
Qed.
End Qz3094.

Module Qz3095.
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
Import Qz22b1 Qz2404 Qz29c9 Qz29a7 Qz2222 Qz2416 Qzd59 Qz198 Qzdb Qz1 Qz2ee0 Qz2ef3 Qz2eeb Qz436 Qz1bf Qz17 Qz946 Qz2ff Qz60f Qz7e Qz3094 Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
packet_reservations s z bs tx msg fence first (fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J. }
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
pose proof(launch_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(indexed_nonce_packet input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia))as Nonce.
refine(packet_reservations_trans s e z _ _ _ _ _ _ _
(packet_reservations_trans e f z _ _ _ _ _ _ Nonce (packet_reservations_frame f z _ _ _ _ _ _ F))).
assert(Move:relocation_step s e bs tx msg fence first).
{ refine(relocation_trans s a e _ _ _ _ _ (relocation_frame s a _ _ _ _ _ A) _).
refine(relocation_trans a b e _ _ _ _ _ (proj2 Step) _).
refine(relocation_trans b c e _ _ _ _ _ (relocation_frame b c _ _ _ _ _ B) _).
exact(relocation_trans c v e _ _ _ _ _ Marked (relocation_frame v e _ _ _ _ _ E)). }
intros X Rx;destruct(Move X Rx)as(Re' & W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End Qz3095.

Module Qz3096.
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
Import Qz464 Qz22b1 Qz29b1 Qz29ab Qz2b51 Qz29a7 Qz21c6 Qz1a59 Qz3 Qz1 Qz436 Qz22 Qz1192 Qz17 Qz2ff Qz2ee1 Qz60f Qz7e Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_alive_packet sel input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->packet_reservations en z bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Time Sponge Ix Addr Created Sp Low Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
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
assert(At:reached Qz1d.entry_call start(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof(created_key_keep en x bs tx msg fence first target (preserve_reservations_frame en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(created_key_reads x bs tx msg fence first target Cx(proj2(proj2 I)))as(Tx & Bl).
pose proof(resident_packet sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B (N.le_trans _ _ _ Time Ck) Sponge target Tx Bl eq_refl (proj1 I))as Keep.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ intros q G.
change(memory last q=memory en q).
rewrite(f_equal fst Data:memory last=memory u).
exact(readable_optional_high input ctxt s0 k x y target _ q sp lower bs pl rows n bo arr tx log builder msg fence first
D At (proj1 I)(or_intror Tx) eq_refl Sp G (N.le_trans _ _ _ Low G) U P B (N.le_trans _ _ _ Time Ck)). }
refine(packet_after_frame en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(packet_reservations_trans en y last _ _ _ _ _ sel (packet_reservations_trans en x y _ _ _ _ _ sel (packet_reservations_frame en x _ _ _ _ _ sel eq_refl) Keep) (refund_reservations y last _ _ _ _ _ sel (refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Qz3096.

Module Qz3097.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qzd6b Qz170e Qz2330 Qz22b1 Qz29a7 Qz1a59 Qz2640 Qzdb Qz1 Qz2efe Qz2efd Qz17c2 Qze5 Qz1192 Qz2ed3 Qz17 Qz1aa7 Qz2e4 Qz50 Qz5 Qz9fd Qz162 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_packet sel {F}(s t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
packet_reservations s t bs tx msg fence first sel /\
(forall q,w2n heap_limit<=w2n q ->memory t q=memory s q).
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & _ & Lim & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address r) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address r))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp r (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp r Ce SlotE H (proj1 Re))as Query.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
split.
- intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations en bs tx msg fence first O X Rm
(preserve_reservations_frame s en _ _ _ _ _ Entry X Old))as Joined.
assert(Bs:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(Tx:Both tx 72)by(left;left;right;split;reflexivity).
assert(Msg:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv Both Bs Tx Msg
Me Joined (or_introl SlotE) Re H Query Tab Key V SetCall)as(Post & Keep & _).
split.
+ exact(runtime_subset t bs tx msg fence first X Both
(owning_state_frame fin t bs tx msg fence first Both Exit Post)(fun b len I=>or_intror I)).
+ intros b len q Part _ _ Cell.
rewrite(f_equal (@memory 64 _) Exit:memory t=memory fin), (Keep b len q (or_intror Part) Cell).
now rewrite(f_equal (@memory 64 _) Entry:memory en=memory s).
- intros q Hi;rewrite(f_equal (@memory 64 _) Exit:memory t=memory fin).
rewrite(arbitrary_key_set_high en fin hp r ca(n2w 1)rv Re H Lim Me Tab Key V SetCall q Hi).
now rewrite(f_equal (@memory 64 _) Entry:memory en=memory s).
Qed.
End Qz3097.

Module Qz3098.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import Qz2f9 Qz2a0 Qz2330 Qz22b1 Qz29a7 Qzdb Qz3 Qz1 Qz1cad Qz2efe Qz2eff Qz17c2 Qze5 Qz248 Qz2ed3 Qz1f2a Qz17 Qz1686 Qz31f Qz7e Qz50 Qz3091 Qz3097 Qz1233 Qz1684 Qz5 Qz1d6a Qz100d Qze84 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_warm_run (s z:S) p ls rt rv:
mapped s ->Qz7e.entry_call s(strlit "warm_address")Qz2330.warm_args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists t,evaluate(warm_call,s)=(None,t) /\state_frame t=state_frame z.
Proof.
intros M(vs & Args & Look & Tick)Run.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
assert(Value:rv=ValWord(n2w 0)).
{ set(en:=set_locals ls(dec_clock s))in *.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),en)=(Some(panSem.Return rv),z))in Run.
destruct(returning_sequence warm_mark _ en z rv eq_refl Run)as(mid & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as E _;exact(eq_sym E)|discriminate End]. }
subst rv;apply N.eqb_neq in Tick.
unfold warm_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Tick,fix_clock_evaluate,Run.
assert(OK:bool_decide(shape_of(ValWord(n2w 0:word 64))=One)=true)by(apply bool_decide_spec;reflexivity). rewrite OK. eexists;split;reflexivity.
Qed.

Lemma creation_warm_live (a e o s:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route (Ix & Quiet & Words & Idx & Pack) Enter Body Fl.
assert(E:x=s /\args=Qz2330.warm_args).
{ change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
pose proof(creation_warm_invocation s o ev rec site _ M Fr Gap
(creation_runtime_row s ev bs pl rows n bo arr tx log builder msg fence first (proj1 Idx)Link)Here
s p ls rt r z Route Ix Enter Body Fl)as Iz.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(warm_address_no_evm(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(creation_warm_run s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(executing_scratch_ptr s ev rec Ex)as(sp & _ & Low & High).
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(_ & _ & It & _).
destruct(creation_warm_packet (fun _ _=>True) s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(Pass & Above).
assert(H:forall q,w2n rec<=w2n q ->memory z q=memory s q).
{ intros q I;rewrite <-(f_equal memory Exit:memory t=memory z);apply Above;change(w2n heap_limit)with scratchStart;lia. }
destruct(creation_above a e o s z ev rec Fr Gap Ix Iz H Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj(lookup_indexes_frame t z _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Exit)It)_)))).
refine(packet_reservations_trans a s z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans s t z _ _ _ _ _ _ Pass (packet_reservations_frame t z _ _ _ _ _ _ (eq_sym Exit))).
Qed.
End Qz3098.

Module Qz3099.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz29ab Qz1d6f Qz29a7 Qz21c6 Qzd62 Qzdb Qz3 Qz95d Qz1 Qz46 Qze5 Qz4d Qz4c Qz2bf Qz1c32 Qz45f Qz1f25 Qz1f28 Qz17 Qz481 Qzed4 Qz2f0a Qz51 Qz3091 Qz484 Qz5 Qz8c Qz64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_live_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
Live x ->qbb o ev rec z ->Live z.
Proof.
intros Fr Gap G D B Keep (Ix & Quiet & Words & Idx & Pack) Iz.
assert(Low:operand_heap x z).
{ refine(conj G(conj D(conj B _))).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia]. }
refine(conj Iz(conj _ (conj _ (conj _ _)))).
- intros rec' q F Gp Cl Hand Away C.
pose proof(Quiet rec' q F Gp Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
refine(conj(proj1(proj1 Iz))(conj _ _)).
+ assert(Eq:forall j,List.In j [8;232] ->gas_cell z ev j=gas_cell x ev j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;
cbn[refund_frame_fields List.In]in J,I;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
intros b c H K;rewrite Eq in H,K by(cbn;auto);exact(proj1(proj2 Cell)b c H K).
+ refine(eq_trans(Keep q _) (proj2(proj2 Cell))).
intros i [<-|I];[apply(proj1 Hand);cbn;auto 8|exact(Away i I)].
- intros i L;rewrite <-(Words i L);unfold gas_cell;apply Keep.
intros j J E;apply(f_equal w2n)in E.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(j<280)by(cbn[refund_frame_fields List.In]in J;intuition lia).
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx)(fun k _=>f_equal (fun g=>FLOOKUP g k) G)
ltac:(now rewrite G) D B (proj2(proj2(proj2 Low))))).
- exact(packet_reservations_trans a x z _ _ _ _ _ _ Pack
(refund_reservations x z _ _ _ _ _ _ (refund_memory x z Low))).
Qed.

Lemma creation_live_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(creation_live_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1 L))).
Qed.

Lemma creation_live_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
Live x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->Live z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1 L)as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_live_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_live_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->Live x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->Live z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1 L)Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1 L)))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qz8c.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_live_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
End LocalWrite.
End Qz3099.

Module Qz309a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd62 Qze5 Qz1c32 Qz1ca7 Qz1f26 Qz1f28 Qz17 Qz2ff Qz48b Qz31f Qz461 Qz3091 Qz3099 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_gas_live root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h Live site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 L)as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.
End LocalWrite.
End Qz309a.

Module Qz309b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz29a7 Qz2317 Qzd62 Qze5 Qz1f28 Qz17 Qz2f0a Qz31f Qz461 Qz3091 Qz1a51 Qz5 Qz13e9 Qz1b14.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_stack_live root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h Live site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At L Enter Run Flow.
destruct L as(Ix & Quiet & W & Idx & Pack).
pose proof(proj1(proj1 Ix))as Sx.
pose proof(stack_inv_q root h o ev rec site f args M Fr Gap Check Here x p ls rt r z At Ix Enter Run Flow)as Iz.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj Iz(conj _ (conj _ (conj _ _)))).
- intros rec' q F G Cl Hand Away C.
pose proof(Quiet rec' q F G Cl Hand Away C)as Cell.
exact(packet_stack_writer root h ev rec' q _ M Fr G (proj1 Cl)site f args Check Here x p ls rt r z At Cell Enter Run Flow).
- intros i I.
exact(proj2(saved_writer_cell root h ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
site f args Check Here x p ls rt r z At (conj Sx(W i I)) Enter Run Flow)).
- refine(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1 Sx))Idx) _ _ D B Low)).
+ intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ apply Keys;now left.
- refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
apply packet_reservations_low.
+ intros X R;refine(runtime_tables_heap_frame x z _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
+ intros q _ H;exact(Low q H).
Qed.
End LocalWrite.
End Qz309b.

Module Qz309c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz242d Qzd62 Qz1bbd Qzdff Qz1cad Qz2e57 Qz436 Qz1bf Qze5 Qz248 Qz1ca5 Qz45f Qz195d Qz1c15 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz2fcb Qz3091 Qz309a Qz3099 Qz309b Qz2fca Qz1233 Qz5 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_checked_live (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Live s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s Live site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fe Gap)as T.
refine(mapped_lexical_check stmt s Live (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_live_clear a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_live_store a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_gas_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_gas_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.

Lemma creation_live_prefix input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct L as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End Qz309c.

Module Qz309d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242d Qz2c8 Qz1425 Qzd62 Qzd95 Qz1bbd Qz1cad Qz2e57 Qz436 Qz1bf Qze5 Qz248 Qz45b Qz1c13 Qz45f Qz191 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz2fcb Qz3091 Qz309c Qz3099 Qz2fca Qz1233 Qz5 Qz1d Qz1c3a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_live_stage (en:S) p mark c yes b (s t:S) r arm:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
prefix_target mark [] p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Live y) ->
checked_extra_effects reject_special(create_direct arm)yes=true ->
(forall u,reached gc_body en yes u ->forall site f args,arm f=true ->calls_here site f args ->
preserves_lexical_invocation yes u Live site f args) ->
reached gc_body en p s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Live t \/exists m last,reached gc_body en b m /\Live m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(mapped_preserved _ _ _ _ Exec Ms)as Mp.
refine(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap
(eq_sym Data) _ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->launch_flow v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_live_first_cut input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_live_stage a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_live_prefix input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v
D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_live_to_nonce input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_live_first_cut input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_live_stage a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End Qz309d.

Module Qz309e.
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
Import Qz2f9 Qz2330 Qz22b1 Qz29a7 Qz1a59 Qz3 Qz1 Qz2ef7 Qz1cad Qz2e57 Qz2efc Qz2f00 Qz2f45 Qz2efe Qz2eff Qze7e Qz17c2 Qz1bf Qze5 Qz248 Qz45b Qz2ed3 Qz1f2a Qz17 Qz2ff Qz60f Qz1686 Qz31f Qz7e Qz50 Qz3096 Qz3091 Qz3098 Qz309d Qz1233 Qz1684 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_alive_live input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Quiet & Words & Ix & Pack) Enter Body Fl.
assert(Read:creation_read_entry s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(direct_alive_readable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_alive_seed s ev M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(creation_alive_packet (fun _ _=>True) input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
pose proof(proj1(created_alive_post input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca
D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia) Index Cx Addr))as Post.
destruct(creation_above a e o w z ev rec Fr Gap Ix0 Iz (fun q H=>High q ltac:(lia)) Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(packet_reservations_trans a w z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans w en z _ _ _ _ _ _ (packet_reservations_frame w en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma creation_to_deploy_sites input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_live_to_nonce input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_live a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_live input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qz309e.

Module Qz309f.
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
Import Qz2ee6 Qz2f9 Qz2342 Qz2330 Qz22b1 Qz2343 Qz1a59 Qz3 Qz1 Qz2ef7 Qz436 Qz46 Qze5 Qzd8a Qz1192 Qz2ed3 Qz17 Qzdfe Qz2f0b Qz60f Qz7e Qz5 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_key_after_alive input ctxt s0 k lower (s z:S) b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->w2n sponge_frontier<=w2n bs ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
created_key s bs tx msg fence first ca ->has_word s(strlit "contract_address")ca ->
storage_key_order bs tx ->active_child s ev ->
Qz7e.entry_call s(strlit "is_account_alive")Qz2330.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
let q:=set_var(strlit "alive")val(set_locals(locals s)z) in
active_child q ev /\lookup_indexes q bs pl rows n bo arr tx log builder msg fence first /\
created_key q bs tx msg fence first ca /\has_word q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & _).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
split.
- change(active_child z ev);unfold active_child.
rewrite(is_account_alive_frame_keys en z _ (proj1 M) Run _ (or_introl eq_refl));exact Ev.
- refine(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(created_key_keep z q bs tx msg fence first ca(preserve_reservations_frame z q _ _ _ _ _ eq_refl)Cz)_)).
unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Lemma creation_gas_key (s t:S) ev bs pl rows n bo arr tx log builder msg fence first ca:
frame_record ev ->active_child s ev ->gas_step s t ev ->gas_locals s t ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
created_key s bs tx msg fence first ca ->has_word s(strlit "contract_address")ca ->
created_key t bs tx msg fence first ca /\has_word t(strlit "contract_address")ca.
Proof.
intros Fr Act (G & D & B & W) Names Ix Created K.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
split;[exact(created_key_regions s t bs tx msg fence first ca Pass Created)|].
unfold has_word;rewrite Names by(left;reflexivity);exact K.
Qed.
End Qz309f.

Module Qz30a0.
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
Import Qzd6b Qz234c Qz234f Qz2352 Qz29a7 Qz1a59 Qz2357 Qz2640 Qz235b Qz2356 Qz1aa3 Qz1aaf Qz3 Qz1 Qz2ef8 Qz2f4b Qz436 Qzd8a Qz22 Qz1192 Qz2ed3 Qz17 Qz946 Qz2ff Qz60f Qz7e Qzf17 Qz50 Qz2041 Qz1a3 Qz5 Qz67b Qzf76 Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem checks_packet sel input ctxt s0 k (s t:S) ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deploy_checks s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
active_child s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory t q=memory s q).
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[exact(packet_reservations_frame s t _ _ _ _ _ _ Eq)|].
intros q _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite (Ka _ (or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & ws & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
destruct(root_window input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia) Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor (N.le_refl _) Spa)as(stop & Out).
destruct(window_indexes a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(lookup_indexes_frame y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib & Pass).
split.
2:{ intros cell High.
rewrite(f_equal memory Et:memory t=memory b),(window_high _ _ _ _ _ _ Out cell High),
(f_equal memory Ea:memory a=memory y),(block_read_mark_high x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark cell),
(f_equal memory Ex:memory x=memory s);[reflexivity|change(w2n heap_limit)with scratchStart;lia]. }
intros X Old.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations x bs tx msg fence first O X R
(preserve_reservations_frame s x _ _ _ _ _ Ex X Old))as Joined.
assert(BsO:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(TxO:Both tx 72)by(left;left;right;split;reflexivity).
assert(MsgO:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined BsO TxO MsgO)as(Y & Keep).
pose proof(runtime_subset y bs tx msg fence first X Both Y(fun _ _ I=>or_intror I))as Ry.
split.
- exact(preserve_reservations_frame b t _ _ _ _ _ Et X
(Pass X(preserve_reservations_frame y a _ _ _ _ _ Ea X Ry))).
- intros base len cell Own _ Bound InCell.
assert(Same:memory y cell=memory x cell).
{ apply(Keep cell cell);split;[lia|exists base,len;exact(conj(or_intror Own)InCell)]. }
destruct Ry as(hy & _ & _ & _ & PtrY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in PtrY;rewrite H in PtrY;injection PtrY as <-.
destruct(Bounds base len Own)as(_ & _ & EndB).
unfold contained_word in InCell.
rewrite(f_equal memory Et:memory t=memory b),(window_low _ _ _ _ _ _ Out cell),
(f_equal memory Ea:memory a=memory y),Same,(f_equal memory Ex:memory x=memory s);[reflexivity|lia|lia].
Qed.
End Qz30a0.

Module Qz30a1.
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
Import Qz22b0 Qz22b1 Qz234c Qz29a7 Qz1a59 Qz3 Qz1 Qz2f15 Qz436 Qz1cb4 Qzd8a Qz22 Qz1192 Qz2ed3 Qz17 Qz946 Qzdfe Qz2ff Qz2ee1 Qz60f Qz19d Qz7e Qz30a0 Qz3014 Qzc2c Qz2041 Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_post_packet sel input ctxt s0 k (en z:S) ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
active_child en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations en z bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(created_key_keep en e bs tx msg fence first target
(preserve_reservations_frame en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(creator_getter_cells input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl (or_intror CeKey) Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(lookup_indexes_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(created_key_keep e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(address_queries mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:active_child x ev).
{ change(active_child mid ev);unfold active_child;rewrite(get_account_frame_keys e mid _ Ce Get _ (or_introl eq_refl));exact Act. }
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(checks_packet sel input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Ax Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx)as(P2 & High).
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(created_key_reads e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
split.
- pose proof(receipt_getter_packet sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
refine(packet_reservations_trans en e z _ _ _ _ _ _ (packet_reservations_frame en e _ _ _ _ _ _ eq_refl) _).
refine(packet_reservations_trans e mid z _ _ _ _ _ _ P1 _).
refine(packet_reservations_trans mid x z _ _ _ _ _ _ (packet_reservations_frame mid x _ _ _ _ _ _ eq_refl) _).
exact(packet_reservations_trans x last z _ _ _ _ _ _ P2(packet_reservations_frame last z _ _ _ _ _ _ Frame)).
- intros q H;rewrite(f_equal memory Frame:memory z=memory last),(High q H).
exact(readable_account_high input ctxt s0 k e mid value q sp lower bs pl rows n bo arr tx log builder msg fence first
D Root (proj1 Ie)target (or_intror Tx) eq_refl Sp H ltac:(lia) U P Get ltac:(lia)).
Qed.
End Qz30a1.

Module Qz30a2.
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
Import Qz2f9 Qz2331 Qz2330 Qz22b1 Qz29a7 Qz1a59 Qz3 Qz1 Qz1cad Qz2efb Qz2f4d Qz2f0e Qz2f0d Qz2f00 Qz2f45 Qz2efe Qz2eff Qz17c2 Qzd91 Qz1bf Qze5 Qz248 Qzd8a Qz45b Qz2ed3 Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz2e4 Qz1686 Qz31f Qz7e Qz50 Qz309e Qz309f Qz30a1 Qz3091 Qz843 Qz1233 Qz1684 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_deploy_live input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Quiet & Words & Ix & Pack) Enter Body Fl.
assert(Read:creation_read_entry s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(direct_account_deployable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_deploy_seed input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_post_packet (fun _ _=>True) input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass & High).
destruct(deploy_post input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_ & Post & _).
destruct(creation_above a e o x z ev rec Fr Gap Ix0 Iz (fun h H=>High h ltac:(lia)) Quiet Words)as(Q & WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans x en z _ _ _ _ _ _ (packet_reservations_frame x en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma creation_to_nonce_sites input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(creation_to_deploy_sites input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_live input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.
End Qz30a2.

Module Qz30a3.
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
Import Qz2f9 Qz232b Qz22b1 Qz2404 Qz29a7 Qz242d Qz1a59 Qzd59 Qz3 Qz1 Qz1cad Qz2edf Qz2ee2 Qz2ee9 Qz2eea Qz2f4e Qz1f27 Qz436 Qz1bf Qze5 Qz248 Qz1192 Qz1f25 Qz1f28 Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz31f Qz7e Qz2f88 Qz3094 Qz3091 Qz1233 Qz1a3 Qz5 Qz1d6a Qz1181 Qz100d Qz1d Qz162.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma contract_at_live (x:S) child bs pl rows n bo arr tx log builder msg fence first:
contract_for x child msg ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\
exists sender,has_word x(strlit "sender_address")sender /\readable_key bs tx msg fence first x sender.
Proof.
intros(b & pl0 & rows0 & n0 & bo0 & arr0 & t & log0 & builder0 & f & i & ca & sender &
_ & _ & (R0 & _ & Fields & Links) & Name & Key & _ & Floor & _) (R & _ & Reads).
pose proof R as(hp & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fence & Msg & Bound & B & T & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & T0 & _).
rewrite B in B0;injection B0 as <-;rewrite T in T0;injection T0 as <-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
exists sender;split;[exact Name|].
destruct Key as[Sep|(Al & Low & X & (h & old & fresh & warm & P & A & L & G & _ & _ & _ & _ & Tail) & Own)];[now left|right].
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))).
Qed.

Lemma creation_nonce_live input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt r z Route (Bank & Quiet & Words & Ix & Pack) Enter Body Fl.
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
cbn[Qz232b.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz242d.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a59.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qz1f25.qbb o ev rec z).
{ refine(nonce_light input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _ (qbb_data o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))). }
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Bank)))as(sp & Sp & LowSp & Hi).
destruct(indexed_nonce_high input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post & High).
destruct(creation_above a e o x z ev rec Fr Gap Bank Bz (fun q H=>High q ltac:(lia) ltac:(lia)) Quiet Words)as(Q & W).
pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit (proj1 Tc) J))as Order.
refine(conj Bz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
exact(indexed_nonce_packet input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End Qz30a3.

Module Qz30a4.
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
Import Qz22b1 Qz1 Qz1cad Qz2f73 Qz1f27 Qz2f45 Qz17c2 Qz1bf Qz248 Qz45b Qz17 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz2f88 Qz30a2 Qz30a3 Qz3091 Qz2fdb Qz2fdc Qz1233 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_body_to_start input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists m last,reached gc_body en gc_rest2 m /\Q m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last /\
(exists child,contract_for m child msg) /\
(forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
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
pose proof(creation_nonce_live input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R Body Low M Fr Gap)as Nonce.
destruct(creation_to_nonce_sites input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col (or_introl(conj eq_refl eq_refl)) At Journal (Contract _ _ At (or_introl eq_refl)))
Run Flow)as[Done|(m & last & Visit & Live & Tail & End)].
- now left.
- pose proof(Contract _ _ Visit (or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce gc_rest2 m _ (or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End Qz30a4.

Module Qz30a5.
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
Import Qz29a7 Qz1002 Qzdf2 Qzdf0 Qz3 Qz2eec Qz1569 Qz437 Qz1bf Qze5 Qz248 Qz22 Qz17 Qz944 Qz2ff Qz2f0a Qz60f Qz63b Qz31f Qz7e Qz3091 Qz1233 Qz1957 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz100d Qze5f Qz1d Qzdf1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_child_live input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (Ix & Quiet & Words & Idx & Pack) Enter Body Fl.
pose proof(direct_child_message input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz437.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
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
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia. }
destruct(creation_above a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz & Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx) _ _ Dom Byte Keep)).
+ intros key I;cbn[table_global_keys List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
apply packet_reservations_low;[|intros b _ L;exact(Keep b L)].
intros X R;refine(runtime_tables_heap_frame x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[registered_handler_keys List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz30a5.

Module Qz30a6.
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
Import Qz22b1 Qz2c8 Qz1425 Qzd95 Qz17dc Qz1 Qz1cad Qz2e57 Qz2f73 Qz1f27 Qz2eee Qz17c2 Qz1bf Qz248 Qz45b Qz1c13 Qz45f Qz191 Qz17 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz30a4 Qz30a5 Qz3091 Qz2fce Qz309c Qz3099 Qz1a3 Qz5 Qz1d Qz1c3a.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Theorem creation_launch_live input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists h z w last v,reached gc_body en gc_rest2 h /\Q h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\Q w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(creation_body_to_start input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->Q pre).
{ intros pre v Prefix Good.
refine(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v tail_effect
tail_pointer_check Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first sc_mark gc_rest2 site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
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
exact(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap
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
End Qz30a6.

Module Qz30a7.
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
Import Qz22b1 Qz23f7 Qz1 Qz1cad Qz2f40 Qz2f73 Qz1f27 Qz17c2 Qz1bf Qz1f28 Qz17 Qz2ff Qz60f Qz7e Qz2fe1 Qz30a6 Qz3092 Qz3091 Qz2fcf Qz3085 Qz2f87 Qz1a3 Qz5 Qz1d Qz2f3f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma create_fields_at_start input ctxt s0 k lower (a u e:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
w2n rec+104<=w2n ev ->creation_pointer_context d e ev rec ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
(forall w last v,reached frame_dispatch_call a sc_call w ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
launch_handler_fields a last ev rec tail) ->
create_body_fields a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder.
Proof.
intros D start U P Site Handler Body Low Me Gap (_ & _ & Setup) Journal Sender Child
en t r At Run Flow Cells Words Index Pass.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(pre & Exec & Eq).
destruct(Setup pre None Exec Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj Words(conj Index Pass)))).
intros c q Fr G Cl Hand _;exact(Cells c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(creation_launch_live input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)
as[(_ & Q & _ & _ & Pack)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ left;exact(conj Q Pack). }
assert(F:create_flow r).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V (proj1(proj1(proj1 Live))) Call Rest F)as Launch.
right;split.
- destruct Cases as[(_ & Ret)|(_ & Err)];auto.
- refine(creation_fields_frame a last t ev rec tail Exit (Child w last v
(reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Call)) Iw Launch Test _)).
destruct Cases as[(-> & _)|(-> & Err)];auto.
Qed.
End Qz30a7.

Module Qz30a8.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242d Qzdb Qz1f27 Qz1b19 Qz17c2 Qz1bf Qz113c Qz22 Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz30a7 Qz3090 Qz3092 Qz3091 Qz2fcf Qz2fe0 Qz3085 Qz2f87 Qz1b90 Qz1a3 Qz5 Qz1d Qz2f3f Qz1175 Qz1173 Qz889 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_handler_from_start root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
(forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
forall w last v,reached frame_dispatch_call a sc_call w ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
launch_handler_fields a last ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Child.
refine(creation_packet_handler root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready _).
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low (proj1 X) Fr Gap Pb Arena (proj1(proj2(proj2 Layout))) Target Link Init Journal Fields Links d e At Eq))as Sender.
refine(creation_after_body root stack l a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r
Nest X Arena Chain Me Flow _).
exact(create_fields_at_start input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder
D U P Site At Body Low Me Gap Ctx Journal Sender (Child d e At Eq)).
Qed.
End Qz30a8.

Module Qz30a9.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2404 Qz29a7 Qz242d Qz2222 Qzd59 Qzdb Qz1 Qz2ef3 Qz2ef5 Qz1f27 Qz1b19 Qz17c2 Qz1bf Qz113c Qz22 Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz3093 Qz3092 Qz3095 Qz3091 Qz30a8 Qz2fcf Qz3085 Qz2f87 Qz1b90 Qz1a3 Qz5 Qz1d6a Qz1d Qz2f3f Qz1175 Qz1173 Qz889 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_throw_fields root stack tail l input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
launch_handler_fields a last ev rec tail.
Proof.
intros D start U P Root Rd Body Cut Nest X Arena Chain Journal (Bank & Quiet & Words & Ix & Pack) Launch Run.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(launch_tables_at_live w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
assert(Any:indexed_start w).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;auto 8. }
pose proof(proj1(indexed_start_throw_parent input ctxt s0 k lower a u w last e ev rec ex
D U P Root Rd Body Cut Fr Gap Any Bank Run))as Bz.
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(prelude_frame_tables w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:has_word s(strlit "cm")m)by(unfold has_word;rewrite Name;exact Cm).
assert(CellS:gas_cell s m 32=panSem.Word ca)by(unfold gas_cell;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
pose proof(creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as Step.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_ & _ & _ & _ & _ & High).
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Bank)))as(q & Q & Low & Cap).
rewrite Sp in Q;injection Q as <-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
pose proof(proj1(creation_above a e e w last ev rec Fr Gap Bank Bz Above Quiet Words))as Cells.
refine(creation_packet_fields a last ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells _).
refine(packet_reservations_trans a w last _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans w s last _ _ _ _ _ _ (packet_reservations_frame w s _ _ _ _ _ _ Frame) _).
refine(packet_reservations_trans s z last _ _ _ _ _ _ Step _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
intros O R;split;[|intros;now rewrite(f_equal fst Data:memory last=memory z)].
refine(proj1(relocation_data z last bs tx msg fence first Data _ _ O R)).
- now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w).
- now rewrite Bl,B,(f_equal be Frame:be s=be w).
Qed.

Lemma creation_handler_from_normal root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
(forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
forall w last,reached frame_dispatch_call a sc_call w ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(None,last) ->
launch_handler_fields a last ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Normal.
refine(creation_handler_from_start root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w last v Hit Live Launch Run [->|(ex & ->)].
- exact(Normal d e At Eq w last Hit Live Launch Run).
- exact(creation_throw_fields root stack tail l input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex
D U P Site Hit Body Low Nest X Arena Chain Journal Live Launch Run).
Qed.
End Qz30a9.

Module Qz30aa.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22b1 Qz2404 Qz241e Qz29a7 Qz242d Qzd59 Qzdb Qz2b9 Qz1 Qz2edf Qz2ef3 Qz1f27 Qz1b19 Qz17c2 Qz1bf Qz46 Qze5 Qz113c Qz22 Qz1f28 Qz2ed3 Qz2edb Qz17 Qz13a3 Qz2fd4 Qz2ff Qz60f Qzf5b Qz7e Qz50 Qz3093 Qz3092 Qz3094 Qz3095 Qz3091 Qz30a9 Qz2fcf Qz2fd5 Qz3085 Qz2f87 Qz1b90 Qz1a3 Qz5 Qz1d6a Qz1d Qzef0 Qz2f3f Qz1175 Qz1173 Qz889 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_live input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(None,mid) ->
exists child z last rv,reached frame_dispatch_call a open_target z /\
start_bindings z ev rec child(n2w 2) /\scalar_locals z(strlit "csnap"::resume_args) /\
guest_arenas z /\creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z /\
launch_for z msg /\evaluate(open_target,z)=(Some(panSem.Return rv),last) /\state_frame mid=state_frame last.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal (Bank & Quiet & Words & Ix & Pack) Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(normal_sc_open w mid ev rec(proj1 Mw)(proj2(launch_forget w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child & s & z & caller & last & rv & Same & Seed & Kind & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(creation_above a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q & W).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path (proj1 T) J))as Order.
refine(conj Iz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(packet_reservations_trans a w z _ _ _ _ _ _ Pack
(packet_reservations_trans w s z _ _ _ _ _ _ (packet_reservations_frame w s _ _ _ _ _ _ Frame) Step)). }
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a open_target z _ D Root Visit (proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path (proj1 journal_globals_fixed)))J)).
- unfold has_word;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)].
- unfold has_word;rewrite Names by (right;left;reflexivity);exact MarkS.
- unfold has_word;rewrite Names by (right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.

Lemma creation_handler_from_open root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
(forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
forall z child last rv,reached frame_dispatch_call a open_target z ->
start_bindings z ev rec child(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return rv),last) ->
launch_handler_fields a last ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Opened.
refine(creation_handler_from_normal root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w mid Hit Live Launch Run.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(creation_open_live input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Journal Live Launch Run)
as(child & z & last & rv & Vis & Bind & Keys & Ga & Lz & Seed & Test & Exit).
exact(creation_fields_frame a last mid ev rec tail Exit
(Opened d e At Eq z child last rv Vis Bind Keys Ga Lz Seed Test)).
Qed.
End Qz30aa.

Module Qz30ab.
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
Import Qz239f Qz22b1 Qz2425 Qz2437 Qz29be Qz29bf Qz29c0 Qz23e2 Qz242d Qz2222 Qz1a59 Qz1f42 Qzd62 Qzdb Qz3 Qz4ac Qz1247 Qz12c7 Qz13ae Qz46 Qze5 Qzd8a Qz22 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:Qzd62.builder_region).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma receipt_creation_child input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_frame_start)entry ->
relocation_step pre entry bs tx msg fence first ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
Ready final /\relocation_step pre final bs tx msg fence first.
Proof.
intros D start U P R Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(launch_start pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(relocation_trans pre entry p _ _ _ _ _ Prior (relocation_frame entry p _ _ _ _ _ E))as Initial.
pose proof(launch_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Rel.
refine(launch_prologue pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(launch_dispatch pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(relocation_trans pre p t _ _ _ _ _ Initial (Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.

Section Start.
Context (bs pl rows n bo arr tx log:word 64).
Context (builder:Qzd62.builder_region).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Lemma creation_start_packets input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_frame_start)entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Tables entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
relocation_step entry final bs tx msg fence first.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(Id:switch_heap entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Init)))as Fields.
unfold remaining_links;split;apply Fields;cbn[tx_rows List.In];tauto. }
exact(proj2(receipt_creation_child entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr cm sender recipient out
D U P R (relocation_frame entry entry _ _ _ _ _ eq_refl) Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh (conj Init Id) J From To A C)).
Qed.
End Start.
End Qz30ab.

Module Qz30ac.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qz241a Qz241b Qzdb Qz2b9 Qz3 Qz2a5 Qz1 Qz150 Qz17 Qz4ad Qzf5b Qz7e Qz50 Qz51 Qzeed Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem creation_packet_site {F} root(start z t:state 64 F) m ev rec ret:
mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")(n2w 2) ->
scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start open_target z ->evaluate(open_target,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(function_body guestFn_frame_open)en /\state_frame en=state_frame z /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link entry cr ev rec(n2w 2)m /\
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
intros M Cm Kind Sc Ev Cur Reach Run.
destruct(creation_open_call root start z t m ret (proj1 M) Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(frame_open_saved_link en opened ev rec(n2w 2)m frame (proj1 Me) Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(frame_open_record_cells en opened ev(n2w 2)m _ Me Ee (ex_intro _ rec Ce) Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite B;exact(mapped_preserved _ _ _ _ Open Me)).
assert(Sr:scalar_locals ready(strlit "csnap"::resume_args))by(unfold scalar_locals,has_word;rewrite L;exact Sc).
destruct(creation_resume_marks root start ready t cr ret After Mr ltac:(rewrite G;exact C) Sr Rest)
as(entry & final & out & Site & Mp & Ge & Sp & O & S & A & Links & Other & Call & End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold frame_link.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->gas_cell entry cr j=gas_cell opened cr j).
{ intros j J;rewrite(Links j J);unfold gas_cell;now rewrite W. }
pose proof(Cells 0 (or_introl eq_refl))as Z;unfold gas_cell in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj _(conj Call End)).
intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qz30ac.

Module Qz30ad.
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
Import Qz2404 Qz241d Qz241f Qz2437 Qz243e Qz243d Qz242d Qz2222 Qz1a59 Qzd59 Qzdb Qz2b9 Qz1 Qz2ef3 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz22 Qz17 Qz946 Qz2ff Qz60f Qzf5b Qz7e Qz50 Qz3093 Qz3091 Qz30ab Qz30ac Qz2f87 Qz1a3 Qz5 Qz67b Qz1d6a Qz1d Qzef0 Qz162 Qz1c8 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_memory input ctxt s0 k lower (a u e z last:S) ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->
relocation_step z last bs tx msg fence first /\
(forall q,w2n rec<=w2n q ->memory last q=memory z q).
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach (_ & Ez & Cz & Cm & Kind) Sc Arena (Bank & _ & _ & Ix & _) Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(launch_tables_at_live z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl & Floor & cm & ca & sender & sp & fp & Cm0 & Target & K & From & Sender & _ & _ & Room & Ptr & _).
unfold has_word in Cm0;rewrite Cm in Cm0;injection Cm0 as <-.
destruct(executing_scratch_ptr z ev rec(proj1(proj1 Bank)))as(top & H & Bound0 & Cap).
rewrite Ptr in H;injection H as <-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_packet_site frame_dispatch_call a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & Other & Call & End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach (proj1 journal_globals_fixed));exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact From|rewrite frame_slot_offset by lia;lia]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At DRun Call)).
split.
2:{ assert(Mode:readable_start_mode entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr m out
D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_ & _ & Keep & _).
intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,frame_slot_offset in Hi by lia;lia]. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
pose proof(creation_start_packets bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P Entry Call TimeE Low Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
refine(relocation_trans z entry last _ _ _ _ _ _ (relocation_trans entry final last _ _ _ _ _ Final (relocation_data final last _ _ _ _ _ End _ _))).
- intros X R;split;[exact(proj1 Switch X(preserve_reservations_frame z op _ _ _ _ _ E X R))|].
intros ptr len Part _ q Cell.
destruct R as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len Part)as(_ & _ & Roof).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold contained_word in Cell;lia.
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End Qz30ad.

Module Qz30ae.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1b12 Qz242d Qz223e Qzdb Qz1b19 Qz17c2 Qz1bf Qz46 Qz113c Qz2edb Qz13a3 Qz60f Qz7e Qz50 Qz3092 Qz30aa Qz30ad Qz2fcf Qz3085 Qz1b90 Qz5 Qz1d Qz2f3f Qz1175 Qz1173 Qz889 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_packet_complete root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
refine(creation_handler_from_open root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq z child last rv Reach Bind Sc ArenaZ Live Launch Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(creation_open_memory input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log builder msg fence first child rv
D U P Site Body Low Fr Gap Journal Reach Bind Sc ArenaZ Live Launch Call)as(Move & Above).
destruct Live as(_ & Cells & _ & _ & Pass).
destruct(creation_packet_fields a z ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells Pass)
as((Heap & (lbl & Place & Slot)) & Keep).
refine(conj(conj _ (ex_intro _ lbl _)) _).
- destruct Chain as(owns & R & Chain).
intros p r I b len Seg q Q.
destruct(Chain p r I b len Seg)as(Own & Floor).
rewrite (proj2(Move owns (proj1(Pass owns R))) b len Own Floor q Q).
exact(Heap p r I b len Seg q Q).
- assert(Same:forall i,i<280 ->gas_cell last ev i=gas_cell z ev i).
{ intros i Hi;apply Above.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold bank_placement;rewrite !Same by lia;exact Place|now rewrite Same by lia].
- destruct Arena as(hp & fp & sp & (Hp & _) & _ & Hi & _).
intros q Own High.
destruct(reject_watch_seed a root stack ev rec tail l hp q Nest X Hp Hi Own High)as(Cls & _).
rewrite (Above q (proj1(proj2(proj2 Cls))));exact(Keep q Own High).
Qed.
End Qz30ae.

Module Qz30af.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz2f7b Qz2081 Qz2083 Qz2094 Qz242d Qz1a59 Qz1f55 Qz2fd0 Qz1b19 Qzd91 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qz113c Qzf43 Qzf Qz2a3 Qz13a3 Qz457 Qz2ea9 Qz60f Qz10 Qz1911 Qz7e Qz50 Qz30ae Qz3085 Qz2e8d Qz3001 Qz302c Qz3040 Qz3031 Qz3033 Qz1b90 Qz1a3 Qz1a70 Qzf0b Qz5 Qz1d Qzc Qz1197 Qz2f1f Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_create_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->Aux x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=240 \/w2n b=245) ->guest_arenas a ->
forall ev rec tail root stack l,current_chain x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.

Lemma payment_create_handler input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->bb_aw_head start lower ->all_creation103 start lower ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
packet_create_handler start head lower bs tx msg fence first Live (fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx (Keys & Targets) Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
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
destruct Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(CallerLinks bs tx Bs Ts)as(Fields & Rows & _).
refine(creation_packet_complete root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder (w2n op)
D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows).
- pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op
AS NC N1 N2 (fun B=>Skip (proj1 B)) NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit (reached_trans _ _ _ _ _ _ Site Hit) Eq))).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c & cr & r & t & _ & _ & _ & _ & _ & (floor & Access) & L & H).
intros h Ptr.
destruct(rebase_child_rows_to_runtime a bs tx h msg fence first owns c floor r t (preserve_reservations_frame x a bs tx msg fence first eq_refl owns R) Ptr Access L H)
as(A & _ & _ & _ & Ra & _).
exists r;split;[rewrite A,L;apply load_cell_word|exact Ra].
Qed.
End Qz30af.

Module Qz30b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2094 Qz1f55 Qz1b19 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qz113c Qzf43 Qzf Qz13a3 Qz457 Qz10 Qz1911 Qz7e Qz3085 Qz1b90 Qz5 Qz1d Qzc Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_paid_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->Aux x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=241 \/w2n b=242) ->guest_arenas a ->
forall ev rec tail root stack l,current_chain x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.
End Qz30b0.

Module Qz30b1.
Import Qz45f Qz29a7.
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
Import Qzdb Qz3 Qz13ce Qz1bf Qze5 Qz2bf Qz2f81 Qz473 Qz113c Qz22 Qz45b Qz1f24 Qz17 Qz946 Qz971 Qz90 Qz2ff Qz60f Qz31f Qz7e Qz461 Qz50 Qz51 Qz300b Qz2fc5 Qz3002 Qz40a Qz255 Qz1b90 Qz1b0a Qz1a3 Qzf0b Qz5 Qz67b Qz1d Qz1197 Qz5f Qz4b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma quiet_heap_word input ctxt s0 k lower (a u h y:S) f ev rec result bs tx msg fence first owns (q:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f)h ->state_frame h=state_frame a ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_tables_owning a bs tx msg fence first owns ->
w2n bs<=w2n q ->allocated_through (w2n q+8)(globals a) ->
(forall pre rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->
launch_flow rr ->launch_cell h ev rec q 0 pre) ->
evaluate(function_body f,h)=(result,y) ->finish_or_error result ->
memory y q=memory a q.
Proof.
intros D start U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R Floor Alloc Writer Run Good.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(path_mapped _ _ _ _ Ma Hit)as Mh.
assert(MG:memory_globals h=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
assert(Loc:launch_location ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);destruct Alloc as(hp & _ & Bound & Hi).
change(w2n heap_limit)with scratchStart in Hi;lia. }
enough(Keep:gas_cell y q 0=gas_cell h q 0).
{ unfold gas_cell in Keep;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep;exact Keep. }
refine(quiet_handler_after_prefix q 0 start h y f ev rec result Kind(proj1 M)
(reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap Loc Writer(executing_stack_data a h ev rec MG Ex)
(buffer_data_transfer a h ev MG Pb)Ah Run Good _).
intros en mid flag Inner Live Quiet Eval Flow.
pose proof(reached_trans _ _ _ _ _ _ Hit Inner)as At.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(generic_exit_pointer_at q 0 en mid h ev rec flag Me Fr Loc Gap Live Eval Flow).
intros ->.
destruct(proj2(generic_publication_records input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Site At)Me (proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Eval))Eval))
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & Words & _).
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a (proj1 Ma) Site (ex_intro _ f(ex_intro _ h(conj Kind(conj Hit Inner)))) bs tx msg fence first owns R q Floor Alloc).
Qed.

Lemma quiet_heap_packet input ctxt s0 k lower (a u:S) op ev rec tail bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
let body:=function_body(opcode_decl op) in
(forall h,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
preserves_invocation(started_prefix body)h(rjbL h ev rec)site name args) ->
(forall h,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
forall pre rr,evaluate(started_prefix body,h)=(rr,pre) ->launch_flow rr ->
packet_reservations a pre bs tx msg fence first (fun b len=>exists p z,List.In(p,z)((ev,rec)::tail) /\relocated_segment a p b len)) ->
forall h y r,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,relocated_segment a p b len ->
forall q,contained_word b len q ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Pb Arena (owns & R & Chain) body Bank Heap h y r Hit Eq Run Flow p z InP b len Seg q InQ.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
destruct(Chain p z InP b len Seg)as(Own & Floor).
pose proof R as(hp & _ & _ & _ & Hp & _ & Lim & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo & Hi).
assert(Through:allocated_through (w2n q+8)(globals a))by(exists hp;split;[exact Hp|lia]).
refine(quiet_heap_word input ctxt s0 k lower a u h y _ ev rec r bs tx msg fence first owns q
D U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R ltac:(lia) Through _ Run _).
- intros pre rr Pre FlowP.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(f_equal(@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals a)as MG.
split.
+ refine(light_launch_prefix_keep start h pre h _ ev rec rr Kind(proj1 M)Root (path_mapped _ _ _ _ M Root)
Fr Gap (Bank h Hit Eq) _ Pre FlowP).
refine(conj(conj(executing_stack_data a h ev rec MG Ex)(fun _ _=>eq_refl))
(conj(buffer_data_transfer a h ev MG Pb)_)).
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena.
+ unfold gas_cell;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj2(Heap h Hit Eq pre rr Pre FlowP owns R)b len q Own
(ex_intro _ p(ex_intro _ z(conj InP Seg))) Floor InQ).
- destruct Flow as[(v & ->)|(err & ->)];[exact Logic.I|reflexivity].
Qed.
End Qz30b1.

Module Qz30b2.
Import Qz45b.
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
Import Qz3 Qzf8d Qze7e Qz2eef Qz1bf Qze5 Qz248 Qz22 Qz2ed5 Qz2ed6 Qz1f24 Qz1f2a Qz17 Qz2ff Qz60f Qz2ef0 Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma read_record_anch input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(light_read_anch input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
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
+ exact(ext_read_above_record input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(price_above_record input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.
End Qz30b2.

Module Qz30b3.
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
Import Qz170e Qz2a0 Qzdb Qz3 Qz1 Qzf0f Qzd91 Qze5 Qz45b Qz1f25 Qz1f28 Qz1f2a Qz17 Qz90 Qz2ff Qz2e4 Qz31f Qz7e Qz50 Qz843 Qz684 Qz5 Qz9fd Qz152 Qzda Qz162 Qz1a2 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem warm_address_record {F}(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps) Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(arbitrary_key_set_high en fin hp r addr(n2w 1)rv(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal (@memory 64 _) FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma warm_inv_record {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' & r0 & hp & addr & Ev' & S168 & Row & Hp & Lim & Addr & HL).
pose proof Ix as((Sx & _) & _).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as <-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_record(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qz30b3.

Module Qz30b4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf0a Qz3 Qzf6c Qz1569 Qz2f20 Qz2f07 Qz13ce Qz1bf Qze5 Qz2bf Qz11d2 Qz45b Qz2072 Qz2edb Qz1f24 Qz1f2a Qz17 Qz946 Qz971 Qz60f Qz31f Qz7e Qz50 Qz51 Qz30b2 Qz30b3 Qz255 Qz1a3 Qzd6c Qz5 Qz1d Qz2077 Qz2080 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma early_record_writer input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL x ev rec x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(started_prefix(function_body f0))e site x ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(early_handler_warm a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(warm_inv_anch input ctxt s0 k lower a u e x0 ev rec started_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(warm_inv_record _ e x0 ev rec site args M Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0 (conj(proj1 I0)(proj1(proj2 I0))) Enter0 Run0 Fl0). }
destruct Layout as(Floor & Order & Ix & Handles).
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(read_record_anch input ctxt s0 k lower a u e x0 ev rec started_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(early_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz30b4.

Module Qz30b5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz223a Qz1918 Qzdb Qz3 Qz1569 Qz2da Qzf95 Qz46 Qze5 Qz2bf Qz113c Qz1bb9 Qz45b Qz1bed Qz45f Qz17 Qz971 Qz1c0b Qz2ff Qz31f Qz7e Qz461 Qz50 Qz51 Qz3087 Qz255 Qz5 Qz1d Qz1197 Qz1a2 Qz5f.
Import Qz308b Qz29a7 Qz29ab Qz29ae Qz2316 Qz21c6 Qz21c7 Qz25f2 Qz64 Qz13ce.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_reservations (start s h pre:S) f0 ev rec r bs tx msg fence first sel:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached Qz1d.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->
let Layout:=fun y=>packet_reservations s y bs tx msg fence first sel in
(forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
forall x p ls rt out z,reached(started_prefix(function_body f0))h site x ->
scratch_watch s ev rec (ev+n2w 112)%w x ->Layout x ->
Qz7e.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->finish_or_error out ->
scratch_watch s ev rec (ev+n2w 112)%w z /\Layout z) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,Qz21c2.preserves_regions s y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qz64.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx
(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0)))). }
refine(proj2(proj1(setup_prefix_watch s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & Lx) & B & A) Enter Eval Good.
assert(Keep:scratch_watch s ev rec a z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(expand_scratch_watch start x z s site' ev rec args p ls rt out a (proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx (launch_expand_packet sel start x z ev rec site' args p ls rt out bs tx msg fence first
(proj1 M)Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good)).
- exact(Writers site name args W Ne Here x p ls rt out z At
(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(packet_reservations_frame s h _ _ _ _ _ sel Eq))
(conj(buffer_data_transfer s h ev MG Buf)Ah)).
Qed.
End Qz30b5.

Module Qz30b6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz1d6c Qz21c2 Qz21c4 Qz2221 Qzd62 Qz3 Qz1 Qz13ce Qz1d74 Qz1d75 Qz436 Qz22 Qzd57 Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz50 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz29af Qz29b0 Qz29a7 Qz2235 Qz116d Qz1170.
Import Qz29b1.
Theorem receipt_ext_packet sel input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
packet_reservations ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run.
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
assert(Key:lookup_key en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(heap_account_read_frame true ex en tx target eq_refl A)(heap_block_read_frame ex en bs target eq_refl B)). }


destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(launch_account_packet sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(packet_reservations_trans ex en z _ _ _ _ _ sel (packet_reservations_frame ex en _ _ _ _ _ _ eq_refl) CacheZ)as PostZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(packet_after_frame ex last1 ef bs tx msg fence first sel Ft1).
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
pose proof(launch_code_packet sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order) Me2 Sk Body2)as Keep.
pose proof(packet_reservations_trans ex en2 z2 _ _ _ _ _ sel (packet_after_frame ex z en2 _ _ _ _ _ sel eq_refl PostZ) Keep)as Cache2.
apply(packet_after_frame ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(packet_after_frame ex u2 last2 bs tx msg fence first sel Final(packet_after_frame ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End Qz30b6.

Module Qz30b7.
Import Qz1d6a.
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
Import Qz25b2 Qz2255 Qzd62 Qzdb Qz3 Qz1 Qzf8d Qz2eef Qz436 Qz46 Qze5 Qz22 Qz1192 Qz2072 Qz1f28 Qz2ed4 Qz2ed5 Qz1f24 Qz11b4 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz96b Qz1a3 Qzd6c Qz5 Qz1d.
Import Qz30b6 Qz29a7 Qz29ae Qz29ab Qz21c6 Qz1157 Qzd57 Qz1155 Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Theorem receipt_price_packet sel input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(cost_program)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
packet_reservations ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

refine(proj2(price_suffix ex ef v (fun y=>rjbL o ev rec y /\packet_reservations ex y bs tx msg fence first sel) Mx Run _
(fun x X=>proj2(proj2(proj1 X))) _ _)).
{ intros x y E Dom B (Bx & Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
refine(packet_reservations_trans ex x y _ _ _ _ _ sel Fx(refund_reservations x y _ _ _ _ _ sel (refund_memory x y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step (Bx & Fx);split;[exact(fresh_light x y o ev rec Fe Gap Step Bx)|].
exact(packet_reservations_trans ex x y _ _ _ _ _ sel Fx(launch_fresh_packet sel x y bs tx msg fence first Step)). }
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
2:{ refine(packet_reservations_trans ex en z _ _ _ _ _ sel (packet_reservations_frame ex en _ _ _ _ _ sel eq_refl) _).
exact(receipt_ext_packet sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge (runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(linked_cache_state_frame ex en _ _ eq_refl Cache)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body). }
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qz30b7.

Module Qz30b8.
Import Qz45b.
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
Import Qz3 Qzf8d Qze7e Qz2eef Qz1bf Qze5 Qz248 Qz22 Qz2ed5 Qz2ed6 Qz1f24 Qz1f2a Qz17 Qz2ff Qz60f Qz2ef0 Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1d Qz1a2.
Import Qz2ed8 Qz29a7 Qz30b6 Qz30b7 Qz9ec Qzd57 Qz50.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma read_packet_anch sel input ctxt s0 k lower(a u e o:S) ev rec mark body site f args bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x f args p ls rt ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(target & Floor & Order & (RM & Cache & Idx) & Addr & Key).
refine(packet_reservations_trans x en z _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ _ eq_refl) _).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(receipt_ext_packet sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor RM Cache Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(receipt_price_packet sel input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Cache Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.
End Qz30b8.

Module Qz30b9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz236f Qzf94 Qzd62 Qzf6c Qz1 Qzf91 Qzf90 Qzf8d Qz159 Qz2f07 Qze5 Qz431 Qz17 Qz2ff Qzf8f Qzf93 Qz7e Qz50 Qz51 Qz843 Qzf83 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Key.
Context (ev rec root bs pl rows n bo arr tx log:word 64) (builder:builder_region) (msg fence first:word 64).
Local Abbreviation LiveAt:=(fun t:S=>message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first).
Hypotheses (Fr:frame_record ev)(Root:frame_record root)(Geo:root=ev \/w2n ev+280<=w2n root).
Lemma delegated_gate_relative (g x:S) val:LiveAt g ->
mapped g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g delegated_warm x ->exists key,has_word x(strlit "code_address")key /\warm_relative_key x(load_table(memory x)ev 168)key.
Proof.
intros Live M Priced Dl Project At.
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

destruct(delegation_charge_key g x ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Rel Run)as(_ & K & Loc).
exists key;split;[|exact K];unfold has_word;rewrite Loc;exact Word.
Qed.

Lemma delegated_binding_relative suffix (mid x:S) val:LiveAt mid ->
below_binding suffix=true ->suffix<>delegated_warm ->mapped mid ->priced_address mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price suffix) mid delegated_warm x ->exists key,has_word x(strlit "code_address")key /\warm_relative_key x(load_table(memory x)ev 168)key.
Proof.
intros Live Checked Ne M Placed Dl At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(delegated_gate_relative g x val (message_setup_same mid g ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live) M (priced_address_data mid g ev val eq_refl Placed) Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply bind_same.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>pose proof(mapped_preserved _ _ _ _ Run (M:mapped g))as Mu end.
destruct(only_binding _ _ _ _ Checked Mu R eq_refl)as(Bad & _).
exact(False_rect _ (Ne(eq_sym Bad))).
Qed.

End Key.
Lemma priced_relative suffix main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
below_binding suffix=true ->suffix<>delegated_warm ->
mapped start ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup main start P ->
reached main start(price_and_warm name suffix)s ->P s ->
reached(price_and_warm name suffix)s delegated_warm x ->
exists key,has_word x(strlit "code_address")key /\warm_relative_key x(load_table(memory x)ev 168)key.
Proof.
intros Checked Ne M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz7e.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail eq_refl)as(Bad & _);discriminate Bad.
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
pose proof(delegation_from_code en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root (Same s en eq_refl Live) Call Inner)as Post;
refine(delegated_binding_relative ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo suffix mid x rv (Same z mid eq_refl Post) Checked Ne (mapped_preserved _ _ _ _ Call Ms)(priced_address_data z mid ev rv eq_refl Placed) _ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz30b9.

Module Qz30ba.
Import Qzf94.
Import Qz236f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz29b2 Qz29a7 Qz236d Qz224f Qz224e Qz2078 Qzf0a Qz3 Qzf6c Qz2f05 Qzf91 Qz2f07 Qz2f06 Qz13ce Qz1bf Qze5 Qz45b Qz1f2a Qz17 Qz971 Qzf88 Qz2076 Qz2ff Qz1cd9 Qz31f Qz7e Qz50 Qz30b9 Qz255 Qzd6c Qz5 Qzf70 Qz1a2 Qz2077 Qz2080 Qz2075 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem quiet_warm_packet sel (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->launch_fn op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->
inner_read_setup (setup_prefix op)z P) ->
forall site x args p ls rt,reached(started_prefix(function_body f0))e site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
packet_reservations x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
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
End Qz30ba.

Module Qz30bb.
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

Import Qz29a7 Qzf0a Qzdb Qz3 Qz1569 Qz2f20 Qz13ce Qz1bf Qz46 Qze5 Qz11d2 Qz473 Qz113c Qz22 Qzd57 Qz2f21 Qz45f Qz2edb Qz1f24 Qz17 Qz946 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz30b4 Qz30b5 Qz30b8 Qz30ba Qz255 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz2077 Qz2080 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_reservations sel input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre r,evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->packet_reservations a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_reservations start a h pre _ ev rec r bs tx msg fence first sel Kind M Root Eq Fr Gap Ex Pb Arena _ Run Flow).
intros site f args W Ne Here x p ls rt out z At ((Sx & Bank & Cell) & Bx & Ax) Lx Enter Eval Good.
assert(Above:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ Above)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
refine(packet_reservations_trans a x z _ _ _ _ _ sel Lx _).
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(quiet_warm_packet sel a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter out z Eval Good). }
destruct Lay as(Floor & Order & Ind & Handles).
pose proof(handler_setup_writer f W Ne Nw)as Ty.
refine(read_packet_anch sel input ctxt s0 k lower a u h x ev rec started_mark _ site f args bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Here Ty _ x p ls rt out z At Ix Enter Eval Good).
intros y py ly rty AtY EntY.
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite <-Lf in AtY,Root,Cbk.
refine(fixed_early_handler_seed input ctxt s0 k lower op h y ev rec bs pl rows n bo arr tx log builder msg fence first site f args py ly rty
D U P Lop Mh Fr Floor Order J Cbk Root AtY _ Ty Here EntY).
rewrite <-Lf in Hit.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit AtY Here)as(q' & Reach & _).
destruct(evaluate(q',y))as[rr zz]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz30bb.

Module Qz30bc.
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

Import Qzf0a Qzdb Qz3 Qz13ce Qz1bf Qz46 Qze5 Qz473 Qz113c Qz22 Qz2f21 Qz45f Qz2edb Qz1f24 Qz17 Qz2ff Qz60f Qz7e Qz50 Qz3087 Qz30b4 Qz308b Qz255 Qz1a3 Qzd6c Qz5 Qz1d Qz2077 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_cells input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre r,evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->quiet_cells a pre ev.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_cells start a h pre _ ev r Kind M Root Eq Pb Arena _ Run Flow).
intros rec' q _ _ (_ & _ & Above & _) _ C site f args W Ne Here x p ls rt out z At
((Sx & Bank & Cell) & Bx & Ax) Enter Eval Good.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 C))))as R'.
rewrite R in R';injection R' as <-.
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep q Above)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
Qed.
End Qz30bc.

Module Qz30bd.
Import Qz30bb Qz1ace Qz2ea9 Qzf17 Qz29a7.
Import Qz30b1 Qz30bc Qz1b90.
Import Qz3087.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2081 BBCopy Qz2094 Qz1f55 Qz1b19 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz113c Qz31c Qz1207 Qz13c1 Qzf43 Qzf Qz2a3 Qz13a3 Qz457 Qz60f Qz10 Qz1911 Qz7e Qz3085 Qz3086 Qz5 Qz1d Qzc Qz1197 Qz2f1f Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_quiet_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=244 \/w2n b=250) ->guest_arenas a ->
forall ev rec tail root stack l,xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.

Lemma payment_quiet_handler input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first(dec_clock x) /\live_lookup_core(dec_clock x)) ->
packet_quiet_handler start head lower bs tx msg fence first Live.
Proof.
intros D start U P RootAt x y j Past On Run Next Cut Lx Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l X Nest Buf Chain.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(buffer_data_transfer x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx)as(AW & Core).
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(quiet_packet_handler tail input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 _).
intros Room Writers.
refine(quiet_packet_from_cells input ctxt s0 k lower a u (w2n op) ev rec root stack tail l
D U P Site Body Low Lop Nest X Arena Room _).
split.
- exact(quiet_setup_cells input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
- exact(quiet_heap_packet input ctxt s0 k lower a u (w2n op) ev rec tail bs tx msg fence first
D U P Site Body Low Lop Fr Gap Ex Pb Arena Chain Writers
(quiet_setup_reservations _ input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2)).
Qed.
End Qz30bd.

Module Qz30be.
Import Qz206d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2f8b BBCopy Qz2094 Qz1f55 Qz437 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qz1ffe Qz1c2 Qz7f Qz2e3 Qz113c Qz22 Qz1f25 Qz2f7d Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz457 Qz60f Qz10 Qz1911 Qz19d Qz31f Qz7e Qz3000 Qz302b Qz3001 Qz1a3 Qz5 Qz1d Qzc Qz2faa Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Definition packet_launch_route (start head:state 64 HostMemory.HostMemory) lower:=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->List.In(w2n b)launch_bytes ->guest_arenas a ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state x ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
banked_buffer_head start y /\(qbb a ev rec u \/child_publication start a a u ev rec tail lower).

Lemma packet_launch_route_at input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
published_launches start lower ->bb_disp_res4 start lower /\payment_rejected start lower ->packet_launch_route start head lower.
Proof.
intros D start U P At Launch (Disp & Reject) x y j Past On Run Next Cut Bank W pc u b a Pc Site Fetch Body NC End No Writer I Arena ev rec tail root stack Chain L Nest Buf.
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[INo _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qz1a3.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
split;[exact(Disp head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)|].
destruct(classic(payment_launch_at a u(w2n b)))as[Success|Not].
2:{ left;destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(executing_stack_data x a ev rec eq_refl L)Buf Fr Gap). }
destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
rewrite <-Q in I;cbn in I;do 6 (destruct I as[I|I];[discriminate I|]);exact I. }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain (executing_stack_data x a ev rec eq_refl L) Nest Buf)as Pub.
destruct Pub as[Keep|(Published & Kind)];[now left|now right].
Qed.
End Qz30be.

Module Qz30bf.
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
Import Qzf61 Qz21c2 Qz2247 Qz21b6 Qz2061 Qz13d2 Qz13cd Qz1b19 Qz1f52 Qz46 Qze5 Qz2e3 Qzd8a Qz1f25 Qz2f7d Qz13a3 Qz1b00 Qz1c3f Qz1b10 Qz50 Qz2ea5 Qz2ecd Qz2ea4 Qz2ea6 Qz2ea3 Qz5 Qz2cd Qz2db Qz1b08.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A successful launch adds a child with scratch-only storage. Rejection
   leaves the same chain. Both paths keep the parent packet headers. *)
Theorem launch_packet_carry (start s t:S) lower ev rec tail root stack (Q:word 64->N->Prop):
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->receipt_order s ->packet_segments s Q ->
(qbb s ev rec t \/child_publication start s s t ev rec tail lower) ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~active_child t ev ->~packet_loss_shape t) ->
receipt_order t /\packet_segments t Q.
Proof.
intros C N (Act & Full & _) Old Seg Route Cells Fresh.
assert(Obs:observed_equal s t ev rec)by(destruct Route as[((St & H) & _)|(H & _)];exact H).
destruct(nested_frame_geometry _ _ _ N)as(((Low & Roof & Room) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fr:frame_record ev)by exact(conj Low(conj Roof Room)).
assert(Back:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r [Pair|I].
- injection Pair as <- <-;exact(packet_headers_preserved s t ev rec Fr Act Cells).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
exact(parked_allocations_high s t ev p r High Fp Above (Full p r I)). }
assert(Prior:packet_order t ((ev,rec)::tail)).
{ refine(packet_order_back s t _ (Old ev rec tail C) _ Back).
intros p r [Pair|I].
- injection Pair as <- <-.
exact(ample_headers s (set_globals(globals s)t) ev rec (proj1 C)(proj1 C) Fr Act Cells).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
exact(ample_parked s t ev p r High Fp Above (Full p r I)). }
assert(P:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,packet_allocations t p b len ->Q b len).
{ intros p r I b len Item;exact(Seg ev rec tail C p r I b len(Back p r I b len Item)). }
enough(Both:forall e top rest,current_chain t e top rest ->packet_order t ((e,top)::rest) /\
forall p r,List.In(p,r)((e,top)::rest) ->forall b len,packet_allocations t p b len ->Q b len).
{ split;intros e top rest K;[exact(proj1(Both e top rest K))|exact(proj2(Both e top rest K))]. }
intros e top rest (E & R & Chain).
destruct Route as[((((Et & Ct & _) & _) & _) & _) | (_ & _ & _ & child & fresh & kind & msg & Et & Ct & _ & _ & Below & NZ & Link & _)].
- unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
exact(conj Prior P).
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro A;rewrite Et in A;injection A as <-;lia. }
assert(Empty:forall b len,~packet_allocations t child b len).
{ intros b len A;apply(Fresh Diff);exists child;split;[exact Et|left;exists b,len;exact A]. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ (spill_child t child fresh ev rec kind msg _ NZ Link Sp) _ Chain)as Eq.
injection Eq as <-.
split.
+ split;[|split;[exact Prior|intros b len A;exfalso;exact(Empty b len A)]].
intros l d A B K;apply(Fresh Diff);exists child;split;[exact Et|right;exists l,d;auto].
+ intros p r [Pair|I];[injection Pair as <- <-;intros b len A;exfalso;exact(Empty b len A)|exact(P p r I)].
Qed.

Lemma launch_packet_post (start x a u y:S) lower root stack ev rec tail l bs tx msg fence first:
state_frame a=state_frame x ->state_frame y=state_frame u ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
preserves_regions a u bs tx msg fence first ->
(qbb a ev rec u \/child_publication start a a u ev rec tail lower) ->
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~active_child u ev ->~packet_loss_shape u) ->
receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros Begin End Chain Nest (_ & Pack & _) Floor Own Order Move Route Cells Fresh.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
assert(Carry:forall Q:word 64->N->Prop,packet_segments a Q ->receipt_order u /\packet_segments u Q).
{ intros Q Old;exact(launch_packet_carry start a u lower ev rec tail root stack Q C Nest Pack
(receipt_order_frame x a Begin Order) Old Route Cells Fresh). }
destruct(Carry (above_message msg)(packet_stack_frame x a msg Begin Floor))as(O & F).
split;[exact(packet_stack_frame u y msg End F)|].
split;[|exact(receipt_order_frame u y End O)].
exact(packet_owner_frame u y bs tx msg fence first End
(packet_owner_move a u bs tx msg fence first (packet_owner_frame x a bs tx msg fence first Begin Own)
Move (fun Q Old=>proj2(Carry Q Old)))).
Qed.
End Qz30bf.

Module Qz30c0.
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
Import Qzd6b Qz6b5 Qz6b3 Qz11fa Qzc30 Qzdea Qzd6c Qz1a51 Qzf0b Qz162 Qzd66 Qz889 Qz4b.
Open Scope N_scope.

Import alignment.

(* Keep the original reservations and admit every sufficiently large
   new interval between the two heap cursors. Table segments are still
   bounded by the old cursor, even when a log vector has moved. *)
Definition grown_regions (owns:word 64->N->Prop) (hp stop b:word 64) (len:N):=
owns b len \/(w2n hp<=w2n b /\24<=len /\w2n b+len<=w2n stop).

Theorem reserve_layout_growth {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first (grown_regions owns hp stop).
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
* split.
-- assert(Post:reusable_instance_group t stop owns ((old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto. }
split;[|exact(proj2 Post)].
intros r I;destruct(proj1 Post r I)as(Ready & Apart).
split;[exact Ready|].
intros b len c k [Before|(Low & _)] Seg.
++ exact(Apart b len c k Before Seg).
++ right;pose proof(ready_segments_below s hp r c k (proj1(proj1 Gr r I)) Seg);lia.
-- split;[exact Unique|intros b len [O|Fresh]].
++ specialize(Bounds b len O);lia.
++ lia.
Qed.
End Qz30c0.

Module Qz30c1.
Import Qzf0b.
Import Qz2ea4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f8b BBCopy Qz20b0 Qz20b3 Qz20b8 Qz2380 Qz1a59 Qz1f4f Qzdb Qz13d2 Qz1b19 Qzd91 Qz1bf Qz2e3 Qz113c Qz17 Qz13a3 Qz2ff Qz1c3f Qz1c41 Qz7e Qz50 Qz51 Qz30c0 Qz2ea5 Qz2ecd Qz2ea6 Qz2ea3 Qz1b90 Qz1b0a Qz5 Qz1d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma log_packet_segments (a u:S) ev rec tail l hp stop root stack (Q:word 64->N->Prop):
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->observed_equal a u ev rec ->heap_ptr_at u stop ->
log_range_origin a u ev rec tail l hp ->gas_cell a l 16<>panSem.Word(n2w 1) ->
packet_segments a Q ->packet_segments u (grown_regions Q hp stop).
Proof.
intros C N (_ & (_ & Tl & _) & _ & L) Obs Ptr
((St & _ & _ & Slot) & Back & top & Top & Origin) Big Old.
unfold heap_ptr_at in Ptr,Top;rewrite Ptr in Top;injection Top as <-.
refine(packet_survivor a u ev rec tail root stack _ C N Tl _ (proj1 St) Obs _).
- intros e t rest Chain p r I b len Item;left;exact(Old e t rest Chain p r I b len Item).
- intros b len [Del|(l0 & c & S0 & D & Cap & Small & Low & ->)].
+ left;exact(Old ev rec tail C ev rec (or_introl eq_refl) b len (or_introl(Back b len Del))).
+ rewrite Slot in S0;injection S0 as <-.
destruct(Origin b c D Cap Small)as[(D0 & C0)|(Floor & Span & _ & [Size|Tiny])];[|right;lia|contradiction].
left;apply(Old ev rec tail C ev rec (or_introl eq_refl));right;exists l,c;auto 8.
Qed.

Lemma log_order_advance (en u:S) root stack ev rec tail l hp bs tx msg fence first owns:
current_chain en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
receipt_order en ->packet_segments en owns ->runtime_tables_owning en bs tx msg fence first owns ->
heap_ptr_at en hp ->observed_equal en u ev rec ->log_range_origin en u ev rec tail l hp ->
receipt_order u.
Proof.
intros C N (_ & (_ & Tl & _) & _ & L) Order Prefix
(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
Ptr Obs ((St & _ & _ & Slot) & Back & top & Top & Origin).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(receipt_order_advance en u ev rec tail root stack C N Tl Order (proj1 St) Obs _ _).
- intros Big q d A D Cap;rewrite Slot in A;injection A as <-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Origin d 1 D Cap Small)as[(D0 & C0)|(_ & _ & Size & _)];[exact(Big l d L D0 C0)|lia].
- intros b len [Del|(q & c & S0 & D & Cap & Small & Low & ->)].
+ exact(or_introl(or_introl(Back b len Del))).
+ rewrite Slot in S0;injection S0 as <-.
destruct(Origin b c D Cap Small)as[(D0 & C0)|(Floor & _)].
* left;right;exists l,c;auto 8.
* right;intros p r I a n W.
pose proof(Bounds a n (Prefix ev rec tail C p r (or_intror I) a n W))as B;lia.
Qed.

Theorem packet_log_dispatch (start en u:S) root stack ev rec tail l op bs tx msg fence first:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
current_chain en ev rec tail ->reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->reserved_log en bs tx msg fence first ev ->
log_tail_apart en ev tail ->gas_cell en l 16<>panSem.Word(n2w 1) ->
receipt_packet_stack en msg ->packet_owner en bs tx msg fence first ->receipt_order en ->
evaluate(frame_dispatch_call,en)=(None,u) ->
xinv ev rec tail l u /\observed_equal en u ev rec /\receipt_packet_stack u msg /\packet_owner u bs tx msg fence first /\receipt_order u.
Proof.
intros M Site Range Fetch Men N X Chain C Buf Arena Ready Res Tail Big Floor (owns & Rt & Prefix) Order Call.
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & MF & FH & _).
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
pose proof(reserved_frozen_log en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as(_ & Bs & Ts & Keep & _ & stop & Top & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
destruct(log_meter_dispatch start en u root stack ev rec tail l op _ _ M Site Range Fetch Men N X Buf Arena
(load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as((_ & Obs) & _).
refine(conj(proj1 Origin)(conj Obs _));split.
- pose proof(log_packet_segments en u ev rec tail l hp stop root stack (above_message msg)
Chain N X Obs Top Origin Big Floor)as More.
intros e t rest K p r I b len Item.
destruct(More e t rest K p r I b len Item)as[Prev|Fresh];[exact Prev|lia].
- split;[|exact(log_order_advance en u root stack ev rec tail l hp bs tx msg fence first owns Chain N X Order Prefix Rt Ptr Obs Origin)].
exists(grown_regions owns hp stop);split.
+ apply(reserve_layout_growth en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
+ exact(log_packet_segments en u ev rec tail l hp stop root stack owns Chain N X Obs Top Origin Big Prefix).
Qed.

Theorem packet_log_iteration (start x a u y:S) root stack ev rec tail l bs tx msg fence first (op:word 8):
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->guest_arenas x ->copy_ready a ->
evaluate(frame_dispatch_call,a)=(None,u) ->
packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros M Site Hit Fetch Begin End Time Chain Nest Full Floor Own Order Xa Buf Arena Ready Call.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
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
split.
- refine(packet_unchanged_chain start x y ev rec tail l Full Chain Time _
(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(state_frame y)p=memory(state_frame x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(packet_stack_frame u y msg End NewFloor)(conj(packet_owner_frame u y bs tx msg fence first End NewOwner)(receipt_order_frame u y End Ou))).
Qed.
End Qz30c1.

Module Qz30c2.
Import Qz2ea4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21c2 Qz2247 Qz13d2 Qz1b19 Qz2e3 Qz13a3 Qz1b00 Qz1c3f Qz1c41 Qz50 Qz51 Qz2ea5 Qz2ecd Qz2ea6 Qz2ea3 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A writer can change the tables and the heap without moving any packet.
   Only scratch-resident headers are needed to identify the old segments. *)
Theorem packet_local_writer (start x a u y:S) root stack ev rec tail l bs tx msg fence first:
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
xinv ev rec tail l a ->xinv ev rec tail l u ->observed_equal a u ev rec ->
preserves_regions a u bs tx msg fence first ->
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Xu Obs Move Keep.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
assert(Carry:forall Q:word 64->N->Prop,packet_segments a Q ->packet_segments u Q).
{ intros Q Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & _) & _).
pose proof Xa as(_ & (Act & Tl & _) & _).
refine(packet_survivor a u ev rec tail root stack Q C Nest Tl Old (proj1(proj1 Xu)) Obs _).
intros b len Item;exact(Old ev rec tail C ev rec (or_introl eq_refl) b len
(packet_headers_preserved a u ev rec Fe Act Keep b len Item)). }
split.
- refine(packet_unchanged_chain start x y ev rec tail l Full Chain Time _
(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(state_frame y)p=memory(state_frame x)p);rewrite End,<-Begin;exact(Obs p L).
- split.
+ exact(packet_stack_frame u y msg End (Carry (above_message msg) (packet_stack_frame x a msg Begin Floor))).
+ split.
* exact(packet_owner_frame u y bs tx msg fence first End
(packet_owner_move a u bs tx msg fence first (packet_owner_frame x a bs tx msg fence first Begin Own) Move Carry)).
* refine(receipt_order_frame u y End _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & _) & _).
pose proof Xa as(_ & (Act & Tl & _) & _).
exact(receipt_order_advance a u ev rec tail root stack C Nest Tl (receipt_order_frame x a Begin Order)
(proj1(proj1 Xu)) Obs (ample_headers a u ev rec (proj1 C)(proj1(proj1(proj1 Xu))) Fe Act Keep)
(fun b len Item=>or_introl(packet_headers_preserved a u ev rec Fe Act Keep b len Item))).
Qed.
End Qz30c2.

Module Qz30c3.
Import Qz2e8d.
Import Qz436.
Import Qz1ace Qz9ec Qzd62.
Import Qz3054.
Import Qz3083 Qz18f8 Qz189c.
Import Qz30af.
Import Qz30b0.
Import Qz30b1 Qz1b90 Qz1c99.
Import Qz1a59.
Import Qz3087 Qz30bd.
Import Qz3085 Qz1c3f Qz13d6.
Import Qz3081.
Import Qz3084 Qz2ff.
Import Qz30be Qz30bf Qzd8a Qz21b6.
Import Qz2ea4.
Import Qzdb.
Import Qz30c1 Qz20b8 Qz17 Qz5f.
Import Qz457.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f8b BBCopy Qz21c2 Qz20c9 Qz2094 Qz2095 Qz1f4f Qz1f55 Qz13d2 Qz1b19 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qz113c Qzf43 Qzf Qz2a3 Qz13a3 Qz1b00 Qz1c41 Qz10 Qz1911 Qz7e Qz50 Qz2e8e Qz2ecd Qz30c2 Qz2ea6 Qz2ea3 Qz1c99 Qz5 Qz1d Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A continuing iteration consumes at least the loop tick. This strict
   bound lets the caller establish its input facts from earlier steps. *)
Definition packet_writer_regions {F}(head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop):=
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->Live x ->live_history Live head x ->
forall a u(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->evaluate(frame_dispatch_call,a)=(None,u) ->
lower<=clock u ->preserves_regions a u bs tx msg fence first /\
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a).

(* These opcodes may change runtime tables but leave all packet headers
   in place. LOG, SELFDESTRUCT and calls also need the allocation case. *)
Import ListNotations.
Definition stationary_writer (v:N):=List.In v [49;59;60;63;71;84;85;93].

(* A covered handler only needs its own dispatch and the runtime
   information at the beginning of that iteration. *)
Definition packet_stationary_step {F}(start head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop) (Covered:N->Prop):=
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a u(op:word 8),state_frame a=state_frame x ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
preserves_regions a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) ->
forall root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) ->
current_chain x ev rec tail ->reserved_full_head start x bs tx msg fence first ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->
Covered(w2n op) ->xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p).

Definition receipt_packet_cases {F}(start head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop) pl rows n bo arr log buf:=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
reserved_full_head start x bs tx msg fence first ->
(forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p) ->
cleanup_step(dec_clock x)y j ->cleanup_exit_sites x y bs pl rows n bo arr tx log buf msg fence first.

Definition packet_store_step {F}(start head:state 64 F) lower bs tx msg fence first (Live Aux:state 64 F->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->
reserved_full_head start x bs tx msg fence first ->
(forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p) ->
Aux x ->
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
reached driver head frame_dispatch_call a ->lower<=clock u ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->
preserves_regions a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) ->
forall root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) ->
current_chain x ev rec tail ->xinv ev rec tail l a ->placed_frame_buffer x ev ->
receipt_order x ->(w2n op=85 ->xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p)) /\
(w2n op=255 ->packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y)).

Lemma packet_switch_byte v:List.In v packet_writers ->~stationary_writer v ->
~List.In v log_bytes ->v<>255 ->List.In v launch_bytes.
Proof.
intros I Fixed Logs Last.
do 8 (destruct I as[Eq|I];[subst v;exfalso;apply Fixed;unfold stationary_writer;cbn;auto 10|]).
do 5 (destruct I as[Eq|I];[subst v;exfalso;apply Logs;cbn;auto 7|]).
do 6 (destruct I as[Eq|I];[subst v;cbn;auto 8|]).
destruct I as[Eq|[]];exact(False_rect _ (Last(eq_sym Eq))).
Qed.

Theorem packet_steps_from_cases (start head:S) lower bs tx msg fence first (Live Aux:S->Prop) Covered pl rows n bo arr log buf floor:
(forall x,Aux x ->payment_key_stack bs tx msg fence first x) ->
cleanup_packet_rule start head lower bs tx msg fence first ->
packet_launch_route start head lower ->packet_quiet_handler start head lower bs tx msg fence first Live ->
packet_paid_handler start head lower bs tx msg fence first Live Aux ->
packet_create_handler start head lower bs tx msg fence first Live Aux ->
packet_stationary_step start head lower bs tx msg fence first (fun x=>(Live x /\live_history Live head x) /\Aux x) Covered ->
packet_writer_regions head lower bs tx msg fence first Live ->
receipt_packet_cases start head lower bs tx msg fence first Live pl rows n bo arr log buf ->
creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
Live x ->active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x) ->
(forall x,Live x ->caller_table_links x) ->
(forall x,Qzf43.driver_prefix head x ->mapped x) ->
(forall x,Qzf43.driver_prefix head x ->creation_journal_names x log) ->
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
(forall x,Qzf43.driver_prefix head x ->lower<=clock x ->guest_arenas x) ->
(forall v,stationary_writer v ->Covered v \/v=85) ->
packet_store_step start head lower bs tx msg fence first Live Aux ->
receipt_packet_steps start head lower bs tx msg fence first Live Aux.
Proof.
intros Keys Pop Launch Quiet Paid Create Solved Pass Cases Geo Addr Warm Links MapHead Jx M BaseStart SpongeStart Arena Class Store x y j Past On Run Next Lx H Ly Time W Evidence Bank Full Floor Own Order.
destruct(packet_owner_reserved start x bs tx msg fence first Full Floor Own)as(Res & Logs).
pose proof(Cases x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Order Res Logs)as Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
split;[intro Done;exact(Pop x y j Past On Run Next Time Bank Done Full Floor Own Order
(cleanup_from_exit start x y j bs pl rows n bo arr tx log buf msg fence first floor
M BaseStart SpongeStart (Jx x Past) (MapHead x Past) Bank Full Own Floor (Warm x Past On ltac:(lia) Lx) Addr (Links x Lx) Geo Run Next Done (Keys x Evidence) (Clean Done)))|].
intros pc u op a Pc Site Fetch Other Call End Here Bound NC EndFull No I.
destruct(Qz2c4.frame_loop_enter x On)as(_ & _ & _ & Positive).
destruct(Pass x Past On ltac:(lia) Lx H a u op eq_refl Here Fetch No I Call Bound)as(Move & Copy).
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 Exec)as(E & Cur & _).
assert(C:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(xinv_data x a root stack ev rec tail l Nest eq_refl eq_refl X).
pose proof(Store x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Res Logs Evidence
pc u op Pc Site Fetch Other Call End Here Bound NC EndFull No I Move Copy root stack ev rec tail l Nest C Xa Buf Order)as(Write & Destruct).
destruct(classic(stationary_writer(w2n op)))as[Byte|OtherByte].
2:{ destruct(N.eq_dec (w2n op) 255)as[Hit|Other255];[exact(Destruct Hit)|].
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|Skip].
2:{ pose proof(packet_switch_byte _ I OtherByte Skip Other255)as Byte.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ca:current_chain a ev rec tail)by exact(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))).
assert(Handlers:launch_handler_sites (w2n op) frame_dispatch_call a a ev rec tail).
{
assert(Chain:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns & Rt & Ch).
exists owns;exact(conj(preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct((N.eqb (w2n op) 244 || N.eqb (w2n op) 250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
(Arena x Past ltac:(lia)) ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb (w2n op) 241 || N.eqb (w2n op) 242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn [launch_bytes List.In] in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
(Arena x Past ltac:(lia)) ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
(Arena x Past ltac:(lia)) ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(owned_launch_fields (w2n op) frame_dispatch_call a a u ev rec tail l bs tx msg fence first
Ca Xa (packet_owner_frame x a bs tx msg fence first eq_refl Own) Byte (reached_root _ _) Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Handlers Call)as(Sites & Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
(Arena x Past ltac:(lia)) ev rec tail root stack C Exec Nest Buf)as(By & Route).
pose proof(publication_fresh start a u ev rec tail lower
(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ M Site)) Route)as Fresh.
pose proof(launch_packet_post start x a u y lower root stack ev rec tail l bs tx msg fence first
eq_refl End C Nest Xa Floor Own Order Move Route Cells Fresh)as Post.
split;[|exact Post].
rewrite EndFull in By,Post|-*.
exact(launch_packet_head start x u lower root stack ev rec tail pc bs tx msg fence first
(path_mapped _ _ _ _ M Site) (Arena x Past ltac:(lia)) Call C Nest Res Move Route By
(proj2(proj2 Post)) Cells Fresh Sites). }
exact(packet_log_iteration start x a u y root stack ev rec tail l bs tx msg fence first op
M Site IsLog Fetch eq_refl End ltac:(lia) C Nest Full Floor Own Order Xa Buf (Arena x Past ltac:(lia))
(Copy(or_intror IsLog)) Call). }
assert(Ready:xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p)).
{ destruct(Class _ Byte)as[Hit|Hit85].
2:{
exact(Write Hit85). }
exact(Solved x Past On ltac:(lia) (conj (conj Lx H) Evidence) a u op eq_refl Site Fetch Call Bound Move Copy root stack ev rec tail l Nest C Res Xa Buf Hit). }
destruct Ready as(Xu & Obs & Keep).
exact(packet_local_writer start x a u y root stack ev rec tail l bs tx msg fence first eq_refl End
ltac:(lia) C Nest Full Floor Own Order Xa Xu Obs Move Keep).
Qed.
End Qz30c3.

Module Qz30c4.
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
Import list.
Import Qz464 Qz216a Qz1d95 Qz109f Qz1bbd Qzdff Qzdb Qz3 Qz2e57 Qz13d6 Qz1710 Qz46 Qze5 Qz4c Qz2bf Qz1cb1 Qz1f29 Qz1688 Qz45b Qz1bed Qz1017 Qz1ca7 Qz45f Qz195d Qz1f26 Qz1f25 Qz1f28 Qz2e7e Qz1c15 Qz17 Qz946 Qz944 Qz2ff Qz48b Qz945 Qz31f Qz7e Qz51 Qz1233 Qz5 Qz100d Qz1b14 Qz9ec Qz6b7 Qz2e7d Qz1a2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition store_clear(ev p:word 64):=
forall i,List.In i [64;72;96;192] ->p<>(ev+n2w i)%w.

Definition store_scratch {F}(s:state 64 F) ev rec l (x:state 64 F):=
qbb s ev rec x /\placeP x ev rec l /\
forall p,kept_class ev rec p ->w2n rec<=w2n p ->store_clear ev p ->
cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).

Lemma store_scratch_keep {F}(s x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
qbb s ev rec z ->
(forall p,w2n rec<=w2n p ->store_clear ev p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap (_ & (_ & Bank & Handle) & Cells) Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i [8;88;232] ->gas_cell z ev i=gas_cell x ev i).
{ intros i K;unfold gas_cell;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal (@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+ rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_ & Away & Eq).
split;[exact St|split].
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+ exact(eq_trans(Keep p Hi Clear)Eq).
Qed.

Lemma store_scratch_high {F}(s x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
(forall k,List.In k Qz1cb1.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall p,w2n rec<=w2n p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(store_scratch_keep s x z ev rec l Fr Gap X
(high_keys_banks s x z ev rec Fr Gap Keys Words (proj1(proj1 X))(proj2(proj1 X)))
(fun p H _=>Words p H)).
Qed.

Lemma store_scratch_lexical {F}(s t o:state 64 F) ev rec stmt r writers l:
checked_extra_effects refund96(create_direct writers) stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s(store_scratch o ev rec l)site f args) ->
store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,memory_globals y=memory_globals x ->Q x ->Q y).
{ intros x y Eq (B & Pl & Cells).
split;[exact(qbb_data o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq (Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,writes_or_reads(create_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold create_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl & Cells).
split;[exact(placement_stack_writer stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(packet_stack_writer stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At (Cells p Cl Hi Clear Init) En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
refine(store_scratch_keep o x z ev rec l Fr Gap (conj Ix Ptr) (charge_inv_q stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl) _).
intros addr _ Clear.
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
refine(store_scratch_keep o x z ev rec l Fr Gap (conj Ix Ptr) (credit_inv_light stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl) _).
intros addr _ Clear.
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.credit_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ [strlit "min"] r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q Data (fun p=>refund96 p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(store_scratch_keep o x z ev rec l Fr Gap Ix
(proj1(refund96_keep x z o ev rec _ _ r0 (ev+n2w 112)%w (or_introl eq_refl) Sp Fr Gap (proj1 Ix) Body Fl)) _).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_ =>
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Fl;contradiction)
end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sp Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Theorem store_scratch_body {F}(s h t:state 64 F) ev rec kb bs lower r l:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(store_scratch_lexical h t s ev rec _ r store_writers l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold store_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) _ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
refine(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) _ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f storage_table_writers)by(unfold storage_table_writers;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G & Words).
exact(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) G Words).
Qed.
End Qz30c4.

Module Qz30c5.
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
Import Qz21c2 Qz223c Qz2b2e Qz1bf6 Qz3 Qz2e5e Qz2e62 Qz13d2 Qz13d6 Qz1b19 Qz1bf Qz46 Qze5 Qz1b09 Qz113c Qz22 Qz1ba9 Qz1baa Qz45b Qz1bed Qz1f28 Qz2e7e Qzf1e Qz17 Qz946 Qz13a3 Qz1b00 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz2e87 Qz2e9b Qz303f Qz2e85 Qz2e86 Qz30c4 Qz2e6a Qz1b90 Qz1b0a Qz1a3 Qz5 Qz67b Qz1d Qz9ec Qz6b7 Qz2e83.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem packet_sstore input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->store_memory lower s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
store_table_duties start lower s ev rec msg ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall watch,contained_word base len watch ->packet_store_sites s lower ev rec msg watch) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St & (Act & _) & Place).
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.
assert(Handler:forall h y r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->
finish_or_error r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).
refine(store_scratch_body s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) _ Body Flow ltac:(lia)).
split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) E) Cell). }
destruct(store_dispatch_handler s t ev rec Fetch Ms Fr Gap St Buf
(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow)) Run)as((_ & Obs) & _).
pose proof(routed_place_dispatch s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap
(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow))) Run)as Post.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
assert(Safe:store_clear ev addr).
{ intros i I Eq;apply(f_equal (@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(active_cell_shape_hp s ev rec hp addr(full_pair s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];
rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(routed_target_cell frame_dispatch_call s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall addr,contained_word base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(store_dispatch_packets input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(packet_calls_from_layout input ctxt s0 k lower s ev rec msg addr D Site U P _
(packet_duties_from_reads start s lower ev rec msg addr Tables (Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz30c5.

Module Qz30c6.
Import Qz1a85 Qz1d6e Qz18bb Qz2e7a Qz9fd.
Import Qz1f25 Qz2e9e Qz3 Qz31f Qz100d.
Import Qz2e88.
Import Qz3042 Qz3044 Qz2ea4 Qz20b8 Qz2081 Qz2ea9 Qz2f1f Qz1c3f Qz1ace Qz2edb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qz242d Qz1a59 Qz1bf Qz1c6 Qz2e3 Qzd8a Qz113c Qz22 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz2e94 Qz2e8d Qz2e8e Qz2e97 Qz3001 Qz2eb0 Qz30c3 Qz30c5 Qz2e87 Qz302c Qz2eb3 Qz3040 Qz3031 Qz3033 Qz303c Qz2ec3 Qz1b90 Qz1b0a Qzf0b Qz5 Qz67b Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_store_at_edges input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->payment_light_sites start lower ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
target_edges start head lower bs tx msg fence first (payment_history Live head) pl rows n bo arr log builder ->
let Aux:=fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x in
packet_store_step start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs
(Keys & Targets) pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx (fun _=>Ly))as Hy.
assert(Test:target_writer a b).
{ split;[split;[exact No|unfold payment_read_byte;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next (conj Lx H)(conj Ly Hy) Cut W Bank Keys Targets
pc u b (conj NC(conj Pc EndFull)) Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e & r & aa & ak & _ & _ & _ & L).
pose proof L as((E & R & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
assert(Eq:state_frame a=state_frame x)by reflexivity.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region & Rt & All).
exists region;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(relocated_segment (state_frame x)p base len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).

split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)
as(_ & Links & W1 & W2).
pose proof Tables as(hp & _ & _ & _ & Ptr & _).
assert(Ca:current_chain a ev rec tail).
{ destruct Chain as(Ev & Cur & Ch);exact(conj Ev(conj Cur(spill_chain_memory x a ev rec _ eq_refl Ch))). }
destruct(destruct_packet_site input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fa Body Bound CallLayout Links (readable_target_frame bs tx msg fence first x a ev eq_refl Target)
Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C
(reserved_log_transfer x a bs tx msg fence first ev Eq (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
(receipt_order_frame x a Eq Order))as(Headers & J).
refine(destruct_packet_return start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _
Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source & Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(dispatch_store_duties input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(store_driver_from_source input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;exact Bound) Source))as Duties.

refine(packet_sstore input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fa Body X Fr Gap (proj2 L) U P Bound Cells Nest Ba C Move
(handler_table_duties input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) (ordinary_store_duties start lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail)) Duties))
_).
intros p r I base len Rel watch Cell.
refine(store_sites_with_original a lower ev rec msg watch
(packet_at_original input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first ((ev,rec)::tail)
D Site ActWarm (proj1 Source) C Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH) site args x' body ls rt v z Lex Call Q En Run' Time') watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0 & RT & Above).
destruct(Above p r I base len Rel)as(Own0 & High).
exists (watched_region base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(runtime_table_restriction a bs tx msg fence first owns0 _ _ RT).
intros b0 n0 (-> & ->);exact Own0.
- refine(conj (conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(rows_frame_step x' (set_locals ls(dec_clock x')) bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(dispatch_store_seed input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH (proj1(proj1 Entry)) ActWarm IxLive Ta (proj1 Source))
as(_ & kb & cm & target & _ & _ & Kb & _ & _ & PtrH & CellH & _).
exact(proj2(store_row_calls_from_reads input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) Jname Source
h AtH EqH kb cm target Kb PtrH CellH site (strlit "get_storage") args x' body ls rt v z
(or_intror(or_intror eq_refl)) Lex Call En Run' Time') eq_refl watch).
Qed.
End Qz30c6.

Module Qz30c7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1ef2 Qz1a59 Qz1bf Qz1c6 Qz2e3 Qzd8a Qz113c Qzf43 Qzf Qz60f Qz7e Qz50 Qz2e71 Qz2ec6 Qz2e9d Qz30c3 Qz2e9c Qz1b90 Qz1b0a Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a) ->
load_packet_site start head lower bs pl rows n bo arr tx log builder msg fence first Live ->
packet_stationary_step start head lower bs tx msg fence first Live (fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e & r & aa & ak & Fr & _ & Gap & L).
pose proof L as((E & R & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.

pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).

destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner & Apart).
destruct(receipt_load_from_owner input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site (proj2 L) Owner)as(Head & Recipient).
refine(packet_sload input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap (proj2 L) U P Time Head Nest Ba C Move _).
refine(dispatch_packet_reads input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak
D Site U P _ (proj1 X) Fr (proj2 L) _ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)
as(_ & ws & item & _ & Work & _ & _ & _ & Pre & Sep).
exists ws,item;exact(conj Work(conj Sep(cache_frame_eq a (state_frame a) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End Qz30c7.

Module Qz30c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1be6 Qzed7 Qz464 Qz1d80 Qz1d95 Qz20d8 Qz1d98 Qz1d97 Qz1be5 Qz1ba1 Qz3 Qz1403 Qz13d6 Qz13ce Qz16f6 Qz1704 Qz16f5 Qz16ff Qz1bf Qz46 Qze5 Qz1cb1 Qzd57 Qz45b Qz13ff Qz1017 Qz17 Qzdfe Qz1bdc Qz90 Qz1233 Qzd6c Qz5 Qz100d Qz9ec Qz18fe Qz6b7 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

(* TSTORE framing does not use a length or a gas bound. *)
Lemma high_bank_only {F}(h x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
bank_words h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
bank_words h z ev rec.
Proof.
intros Fr Gap (Live & Obs) Keys Words.
pose proof(executing_stack_floor x ev rec Live)as Lo.
split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a A=>Words a (N.le_trans _ _ _ Lo A)) Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(executing_stack_floor x ev rec Live)as Floor.
destruct A as[[(off & Small & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Theorem tstore_banked_only {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
executing_stack_state h ev rec ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(checked_lexical_exit (function_body guestFn_op_tstore) h (fun x=>bank_words h x ev rec)
(fun x y H _ _ W=>bank_words_data h x y ev rec H W) tstore_allowed _ M tstore_checked r t
(conj Live(fun _ _=>eq_refl)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Bank En Body Flow.
exact(banked_stack_invocation _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(bank_words_data h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(high_bank_only h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(high_bank_only h x z ev rec Fr Gap W).
+ exact(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.

Theorem tstore_dispatch_banked_only {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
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
bank_words s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 93)) z _ _ _
(fun x=>bank_words s x ev rec) r tstore_route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(bank_words_data s x y ev rec Eq B).
- intros y o Body Flow.
exact(tstore_banked_only h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready (proj1(proj1 Live)) Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End Qz30c8.

Module Qz30c9.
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
Import Qz21c2 Qz223c Qz2b2e Qz2b2d Qz2e5e Qz13d2 Qz13d6 Qz13ce Qz1b19 Qz1704 Qz16f5 Qz16ff Qz1bf Qze5 Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1bed Qz17 Qz13a3 Qz90 Qz1b00 Qz2ff Qz7e Qzf17 Qz51 Qz2e6a Qz30c8 Qz1b90 Qz1b0a Qzd6c Qz5 Qz67b Qz1d Qz4b.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

(* TSTORE can mutate the transaction tables. It suffices to frame the
   actual relocated arrays, including those of suspended frames. *)
Theorem packet_tstore input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & Hp & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(tstore_dispatch_placement s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap (conj(conj St Place)Buf) R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post & _).
destruct(tstore_dispatch_banked_only s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_ & Obs).
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_target_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- now left. }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz30c9.

Module Qz30ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import Qzd6b Qzdf9 Qz2f9 Qz464 Qz2a0 Qz1a59 Qz1d96 Qz1cc0 Qz101c Qz3 Qz1bf9 Qz16db Qz1d73 Qz17e Qz16f6 Qz16f2 Qz16f4 Qz1710 Qz16f5 Qze5 Qz16e9 Qz1688 Qzd57 Qz45b Qz17 Qzdfe Qz944 Qz63 Qz1793 Qz945 Qz1647 Qz1242 Qz31f Qz7e Qz50 Qz2e76 Qzd6c Qzf0b Qz5 Qz67b Qz13ac Qz100d Qz9ec Qz6b7 Qz6b0 Qz162 Qz8c Qz12b9 Qz4b.
Import Qz16ea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qz1242.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qz1242.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qz1242.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
state_frame y=state_frame x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq (owns & b & n & R & Rest).
exists owns,b,n;exact(conj(preserve_reservations_frame x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem owner_jcall_packet {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
Qz7e.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run Item.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f2.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run (packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f2.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run (packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Qz7e.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma transient_packet_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz7e.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I Item).
Qed.

Theorem transient_packet_word {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold heap_ptr_at in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n(block_key_address bs)+52<=w2n a /\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold contained_word in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(block_key_address bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz1688.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(combine_runtime_regions e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k).
assert(R2:runtime_tables_owning x2 bs tx msg fence first wide).
{ refine(owning_storage_key_frame e x2 bs tx msg fence first wide Both _ (proj1 Order)(proj2 Order) _ _ _ _).
- right;left;apply Qzdf9.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(store_eval_frame _ _ _ _ E5)as(_ & G5 & _ & Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4' & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:runtime_tables_owning x5 bs tx msg fence first wide).
{ refine(reserved_tables_across_older_frame x2 x5 bs tx msg fence first h (heap_next h (n2w 32)) wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold heap_ptr_at;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest Item5)(Keep a (proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz7e.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run (packet_word_frame y (set_locals ls(dec_clock y)) bs tx log msg fence first addr eq_refl Item)).
Qed.
End Qz30ca.

Module Qz30cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz1cd4 Qz3 Qz16f1 Qz16f5 Qz46 Qze5 Qz941 Qz17 Qz1686 Qz31f Qz7e Qz2e76 Qz1684 Qz5 Qz100d Qz162.
Import Qz16ea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem tstore_packet_entry {F}(h y:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz7e.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->
journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit (owns & base & len & R & Item & Floor & Cell).
pose proof(proj1 M)as C;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->tstore_side ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _) Q;subst a;rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[function_body guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(C1':code x1=guest_table)by(rewrite C1;exact C).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=guest_table)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=guest_table)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(charge_call x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(Cx4:code x4=guest_table)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(u256_call x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(Cx6:code x6=guest_table)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(arith_runtime2 h x7 bs tx msg fence first owns _ (w2n bs) R Tables Prefix (N.le_refl _) _ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top & _ & _ & _ & H & _ & Cap & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:tstore_side ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite (M6 a (proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a (Off 64 a ltac:(lia) Side)(Off 184 a ltac:(lia) Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia) Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia) Side)).
rewrite M1;reflexivity.
Qed.
End Qz30cb.

Module Qz30cc.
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
Import Qzed7 Qz464 Qz21c2 Qz1d80 Qz1f11 Qz1d95 Qz1d98 Qz1d97 Qz3 Qz2e5e Qz2da Qz13d2 Qz13d6 Qz13ce Qz1b19 Qz1704 Qz16f5 Qz16ff Qz1bf Qze5 Qz1cb1 Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz45b Qz1bed Qz1017 Qz17 Qzdfe Qz13a3 Qz1bdc Qz90 Qz1b00 Qz2ff Qz7e Qzf17 Qz51 Qz2e76 Qz30c9 Qz2e67 Qz2e6a Qz30ca Qz30cb Qz1233 Qz1b90 Qzd6c Qz5 Qz67b Qz100d Qz1d Qz1b14 Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem transient_packet_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n bs<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;destruct High as[H|[H _]];destruct Order;lia. }
destruct Bounds as(AfterMsg & LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words addr (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_packet_observe input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Cells:kept_class ev rec addr /\handler_outside ev rec addr /\cellP s ev rec addr(memory s addr)).
{ apply below_slot;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia. }
destruct Cells as(Clear & Hand & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem packet_tstore_ready input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(packet_tstore input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p r I b len Dseg)as(O & Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr
D Site Fetch Run (proj1 X) Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj (or_introl Floor) Cell))).
Qed.
End Qz30cc.

Module Qz30cd.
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

Import Qz1d6d Qz223c Qz20c7 Qz3 Qz2da Qz13d2 Qz13d6 Qz1b19 Qz1bf Qz113c Qz45b Qz1bed Qz1c9a Qz17 Qz946 Qz13a3 Qz1b00 Qz7e Qz50 Qz2e6a Qz1a3 Qz5 Qz1cd2 Qz1b14 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Use the dispatch itself as the root of both handler paths. The
   clock bound thus comes from the actual return of this instruction. *)
Theorem packet_simple_dispatch {F} main(start a u:state 64 F) lower root stack ev rec tail l op bs tx msg fence first hp:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
(forall h y r,reached main start (function_body(simple_decl op))h ->
reached frame_dispatch_call a (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->
finish_or_error r ->lower<=clock y ->
(rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) /\
forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->kept_class ev rec p ->handler_outside ev rec p ->operand_untouched ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Proof.
intros Byte Site Fetch M Nest X Hp Hi Body Run Low.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor a ev rec (proj1 X))as Floor.
assert(Post:forall h y r,reached frame_dispatch_call a (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
(rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) /\
forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->kept_class ev rec p ->handler_outside ev rec p ->operand_untouched ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)).
{ intros h y r Path Eq Eval Good.
exact(Body h y r (reached_trans _ _ _ _ _ _ Site Path) Path Eq Eval Good
(N.le_trans _ _ _ Low (reached_subrun_clock _ _ _ _ _ _ _ _ Path Run Eval))). }
destruct(simple_packet_dispatch frame_dispatch_call a a u root stack ev rec tail l op bs tx msg fence first
Byte (reached_root _ _) Fetch M Nest
(fun h y r Path Eq Eval Good=>proj1(Post h y r Path Eq Eval Good)) Run)as((Xu & _ & Obs) & _).
split;[exact Xu|split;[exact Obs|]].
intros p Own High.
destruct(packet_scratch_shape a root stack ev rec tail l hp Nest X Hp Hi p Own High)as(C & H & U & L & Cell).
exact(simple_target_cell frame_dispatch_call a a u ev rec op p Byte (reached_root _ _) Fetch M Fr Gap Floor H
(fun h y r Path Eq Eval Good=>proj2(Post h y r Path Eq Eval Good)p Own High C H U L Cell) Run).
Qed.
End Qz30cd.

Module Qz30ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1d6c Qz224b Qz20bf Qz13d2 Qz13d6 Qz1d76 Qz1b19 Qz436 Qz1bf Qz113c Qz22 Qz1bed Qz2f90 Qz2f8e Qz2f92 Qzf1e Qz17 Qzdfe Qz13a3 Qz90 Qz11d3 Qz1b00 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz30cd Qz1b90 Qz5 Qz1cd2 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem packet_account input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(op=49 \/op=63 \/op=59) ->
reached Qz1d.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Kind At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(packet_simple_dispatch _ start s t lower root stack ev rec tail l op bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
split.
- split.
+ destruct Kind as[->|[->| ->]].
* exact(balance_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(extcodehash_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(extcodesize_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
+ assert(BufH:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Light:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
destruct Kind as[->|[->| ->]].
* exact(proj2(proj1(account_tail_light input ctxt s0 k _ bal_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape (proj1 account_tails_checked) Visit Light U V Run Good Ty))).
* exact(proj2(proj1(account_tail_light input ctxt s0 k _ Qz1d6c.hash_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape (proj2 account_tails_checked) Visit Light U V Run Good Ty))).
* destruct size_checks as(Ct & Cc & Ka & Kc).
exact(proj2(proj1(ext_tail_light input ctxt s0 k _ size_charge size_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order Visit Light Floor U V Run Good Ty))).
- intros addr _ _ Cls Hand Unt Rx Live.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal (@memory_globals _)Eq) Live)as Ch.
destruct Kind as[->|[->| ->]].
+ destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge bal_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape (proj1 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+ destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge Qz1d6c.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape (proj2 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+ destruct (proj2 size_checks) as(Cc & Ka & Kc).
exact(lookup_tail_cell true input ctxt s0 k _ size_charge size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape (proj1 size_checks) Cc Ka Kc (fun _=>Order) Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
Qed.
End Qz30ce.

Module Qz30cf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz224b Qz1d81 Qz21c5 Qz1d84 Qz21ab Qz1918 Qz11a8 Qzdff Qzdb Qz3 Qz1c12 Qz1d83 Qz46 Qz113c Qz45b Qz1bed Qz45f Qz1c9a Qz17 Qz13a3 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz51 Qz5 Qz1d6a Qz1197 Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Hypothesis Clear:copy_clear ev rec addr.
Definition copy_end_inv (x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\cellP x ev rec addr(memory h addr).

Lemma buffer_end (x z:state 64 F) args p ls rt r:
panSem.code x=guest_table ->copy_end_inv x ->copy_span x ev args ->
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_end_inv z.
Proof.
intros Cy (J & Buf & Cell) Span En Body Flow.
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
- exact(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Cell (proj1(proj1 Jz)) High).
Qed.

Lemma copy_end (x z:state 64 F) r:
mapped x ->copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_inv).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & K);exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_end u y args p ls rt o (proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ (reached_root _ _)B E Lf).
- destruct(Guard _ _ (reached_root _ _)B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(phrase_cell copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap (proj1 Clear) K R Lf).
Qed.
End Window.
End Qz30cf.

Module Qz30d0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d6c Qz224b Qz1d81 Qz22c5 Qz1d82 Qz20c0 Qz20c5 Qz20c6 Qz21c5 Qz1d84 Qz224a Qzd62 Qzdb Qz3 Qz1 Qz1cad Qze7e Qzf95 Qz1d76 Qz436 Qz46 Qz113c Qz22 Qz45b Qz1bed Qz1c9a Qz1f25 Qz2ed4 Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz51 Qz30cf Qz684 Qz1a3 Qz5 Qz1d Qz1197 Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem receipt_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1d.entry_call start fb h ->copy_ready h ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t /\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Clear Lo Cell Run Good Low.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_watch input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(conj(proj1(proj2(proj1 Done)))(proj2(proj2 Done))). }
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
pose proof(copy_expand_watch start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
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
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
pose proof(high_cell_step en z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1 Jz)) HighZ)as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Ready h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }
destruct(copy_end h root stack ev rec tail l bs tx msg fence first addr N Clear u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))
Span Tail Good)as(Last & _ & Field).
exact(conj(rj_frame fin t h root stack ev rec tail l bs tx msg fence first N (eq_trans F Ft) Last)
(cellP_data fin t ev rec addr _ (f_equal (@memory_globals _) (eq_trans F Ft)) Field)).
Qed.
End Qz30d0.

Module Qz30d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qz1d6c Qz20c5 Qz20c6 Qz223c Qz1bf6 Qz13d2 Qz13d6 Qz1b19 Qz436 Qz1bf Qz46 Qz1b09 Qzd8a Qz113c Qz22 Qz1bed Qz1c9a Qz2f8e Qz2f9d Qz2f9e Qzf1e Qz17 Qzdfe Qz13a3 Qz90 Qz11d3 Qz1b00 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz30d0 Qz2f97 Qz30cd Qz1b90 Qz5 Qz1cd2 Qz1d Qz1197.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem packet_extcopy input ctxt s0 k s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
copy_ready s ->
reached Qz1d.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Ready At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In 60 simple_ops)by(cbn;auto 8).
refine(packet_simple_dispatch _ start s t lower root stack ev rec tail l 60 bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(BufH:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i K;apply frame_slot_offset;pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
change(dimword 64)with 18446744073709551616;lia. }
pose proof(proj1(proj1(proj2 X0)))as Full.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->
rj_inv h ev rec tail l bs tx msg fence first y /\cellP y ev rec p(memory s p)).
{ intros p Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X0 Hp Lim p Own High)as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:p<>(ev+n2w 32)%w /\p<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp p (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Lim;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
rewrite <-(f_equal (@memory _ _) Eq:memory h=memory s).
refine(receipt_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p
D Visit Rh Order BufH Bh Floor U V (conj Cls(conj Unt(conj Rx Skip))) Lo _ Run Good Ty).
rewrite(f_equal (@memory _ _) Eq:memory h=memory s);exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) Eq) Cell). }
split;[split|intros p Own High _ _ _ _ _;exact(proj2(Keep p Own High))].
- refine(proj1(Keep (ev+n2w 88)%w _ _)).
+ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left].
+ rewrite Off by lia;lia.
- assert(Light:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
assert(Watch:copy_field ev msg ev 112)by(left;auto).
destruct(copy_lookup_light input ctxt s0 k h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ev 112 Watch
D Visit Order Light Floor U V Run Good Ty)as[Done|(Warm & Code & x & last & Path & Mx & Jx & Ptr & Tail & Frame)].
+ exact(proj2(proj1 Done)).
+ pose proof(path_mapped _ _ _ _ M Visit)as Mh.
destruct(copy_tail_light x last h ev rec r msg ev 112 Watch Mx Fr Gap Jx Ptr
(copy_ready_span s ev rec Ms Fr Gap St Buf Ready h Eq (seen_journal_cells h ev (proj1 Mh) Warm Code) x Path)
Tail Good)as(Q & Slot).
exact(buffer_data_transfer last y ev (f_equal (@memory_globals _)Frame)(proj2 Q)).
Qed.
End Qz30d1.

Module Qz30d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1a59 Qz18f8 Qz1c6 Qz113c Qz13c1 Qz2a3 Qz13a3 Qz7e Qzf17 Qz50 Qz30c3 Qz30cc Qz1b0a Qz5.
Import Qz30ce Qz60f Qz2ea9 Qz1ace Qz1ba9 Qzf43 Qz2c4 Qzf Qzf23 Qzf1e Qz436 Qzd6c Qz1bf Qzd8a Qz13ce Qz17.
Import Qz30d1 BBCopy Qz1b90.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition account_packet_byte (v:N):=(v=49 \/v=63 \/v=59) \/v=60.

Lemma packet_account_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->
w2n sponge_frontier<=w2n bs /\active_warm_driver bs pl rows n bo arr tx log builder msg fence first a /\live_lookup_core a) ->
packet_stationary_step start head lower bs tx msg fence first Live account_packet_byte.
Proof.
intros D start U P Tables x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(Floor & (e & r & aa & ak & _ & _ & _ & L) & Core).
pose proof L as((E & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq owns R)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct Byte as[Acc|Code].
- exact(packet_account input ctxt s0 k a u (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles (proj2 L) Ba Fetch Run Time).
- rewrite Code in Fetch.
exact(packet_extcopy input ctxt s0 k a u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D (Copy(or_introl Code)) Site U P Floor Order Nest X C Handles (proj2 L) Ba Fetch Run Time).
Qed.
End Qz30d2.

Module Qz30d3.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qz9b7 Qzfd7 Qz29d Qzd62 Qz3 Qz4ac Qz1 Qz2d8d Qz2d7d Qz18ed Qz2d8f Qz2f4 Qzd68 Qz436 Qze5 Qz2d8e Qz46b Qzd8a Qz22 Qz99b Qz17 Qz9e3 Qz1965 Qz3a5 Qz18d2 Qz146f Qz2ff Qz60f Qz67e Qz1b1c Qzef9 Qz19d Qz7e Qz13bb Qz18e7 Qz18a4 Qz18be Qz1a3 Qz5 Qz1d Qz1e3b Qz1830 Qz4b.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Parameters.
(* Both system and ordinary account reads descend from the block output
   initializer. The witness only needs the nibble location on this path. *)
Definition under_output {F}(start:state 64 F) root en:=
exists out,reached Qz1d.entry_call start output_init out /\reached output_init out root en.

Lemma under_output_nibble input ctxt s0 k root after p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start root after ->reached root after p en ->input_nibble_order start pl ->
exists nib,FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start (out & R & Sub) To Bound.
pose proof(reached_trans _ _ _ _ _ _ Sub To)as Later.
destruct(output_nibble_order input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply (Bound nib);rewrite (output_descendant_nibble_origin input ctxt s0 k out en p D R Later) in N;exact N].
Qed.

Theorem output_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached Qz1d.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->scratch_order(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
assert(Updates:read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch getter).
{ split.
- exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch (or_intror(or_introl eq_refl)) Me Sub (fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut). }
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_introl eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(under_output_nibble input ctxt s0 k getter en after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site)
High Ptr Max Sp (proj2 Range) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;lia.
+ destruct ProofBatch0118.Qz2d8f.pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.

Theorem output_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached Qz1d.entry_call start getter en ->
frame_record ev ->w2n rec+104<=w2n ev ->startup_stack en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
startup_stack mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:scratch_order(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>getter_keeps_frame_key en mid _ key Ce I Run).
split;[unfold active_child in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(placed_stack_from_fields en mid ev Stack).
+ intros a Field;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap Field))as Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(output_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) _ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _ (proj1 Fr) Above).
+ destruct(getter_returns_order en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.

Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->under_output start root after.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R (reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End Qz30d3.

Module Qz30d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d1 Qz9b7 Qz13e7 Qz3 Qz2f5 Qz437 Qz436 Qz22 Qz17 Qz9e3 Qz60f Qz19d Qz7e Qz1a73 Qzc77 Qzf0b Qz5 Qz1d Qz18d0 Qz189c Qzd0d Qzd19.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem payment_witness_links body input ctxt s0 k en last lower bs tx msg fence first nib rv (owns:word 64->N->Prop):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
runtime_tables_owning en bs tx msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
caller_table_links en ->caller_table_links last.
Proof.
intros Kind Prefix D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Inv as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(witness_word_kept_sr en last x rv C);[|exact Run].
apply(initialized_witness_word_sr input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(returning_marked_heap_floor body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)g=FLOOKUP(globals en)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g ws_member body=true)by(destruct Kind as[->| ->];assumption).
exact(run_keeps_key _ _ G (body,en) C K _ _ Run).
}
refine(payment_links_window en last bs tx msg fence first hp next owns hp 0 lo Inv Hp H
(proj1 Span) ltac:(left;lia) (or_intror eq_refl) _ _ Dom Byte L (or_intror Prefix) (fun a X Y _=>Old a X Y)).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
End Qz30d4.

Module Qz30d5.
Import Qz30d3.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qzd62 Qz3 Qz1 Qz18ed Qzd68 Qz436 Qz22 Qz45b Qz17 Qz18d3 Qz2ff Qz60f Qz67e Qz31f Qz7e Qz1a73 Qz30d4 Qz18e7 Qz18a4 Qz18be Qz1a3 Qzf0b Qz5 Qz1d Qzde9 Qz1830 Qz189c.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d7d Qz2d7e.
Section ReadLinks.
Variable deploy:prog 64.

Definition payment_deploy_sets {F}(en:state 64 F) lower bs tx msg fence first owns :=
forall site args x body ls rt r z,
reached deploy en site x ->calls_here site (strlit "htab_set") args ->
Qz7e.entry_call x (strlit "htab_set") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->runtime_tables_owning call bs tx msg fence first owns ->
caller_table_links call ->caller_table_links z.

Theorem payment_observed_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz1d.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch deploy ->
payment_deploy_sets en lower bs tx msg fence first owns ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->caller_table_links mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Before Updates Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Included _ _ (or_intror(conj eq_refl eq_refl))) Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0117.Qz2d7e.pre_getter_checked]) caller_table_links mid val _ _ _ Me Run Time Updates Init Links).
- intros s t h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
exact(Sets site args x body ls rt r z Site Args Enter Body Flow Cut (proj1 Reg) Q).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
Qed.

Theorem payment_deploy_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz1d.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
payment_deploy_sets en lower bs tx msg fence first owns ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(payment_observed_links Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val (fun _=>False) D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included (fun _ E=>False_rect _ E) _ Sets Init Links)).
- split.
+ exact(creation_read_setters deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
(fun _=>False) Choice Me Included (fun _ E=>False_rect _ E) Key).
+ intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
Qed.
End ReadLinks.
End Qz30d5.

Module Qz30d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz972 Qz973 Qz6b5 Qz3 Qz1 Qz18ed Qz12c7 Qz17 Qz2ff Qz67e Qz945 Qz30d5 Qz1a7a Qz5 Qz6b0 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Theorem payment_deploy_setters {F} deploy (Source:creation_read_root deploy)(en:state 64 F) lower bs tx msg fence first (owns:word 64->N->Prop) arg:
mapped en ->owns bs 80 ->owns tx 72 ->
has_word en(strlit "addr")arg ->owned_query 20 owns arg ->
payment_deploy_sets deploy en lower bs tx msg fence first owns.
Proof.
intros M B T0 Addr Operand site args x body ls rt r z At Here Enter call Ev Flow Cut Reg Links.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination deploy en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
exact(payment_runtime_set call z bs tx msg fence first owns false (Build_record_table 8 20 24 32)
dst arg (n2w 1) v Reg B T0 Links ltac:(intro E;discriminate E) ltac:(left;reflexivity)
Slot Mx Dst Key Val (proj1 Operand) (proj2 Operand) Ev).
- rewrite Bs in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
exact(payment_runtime_set call z bs tx msg fence first owns true account_index_table
dst arg (n2w 1) v Reg B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val (proj1 Operand) (proj2 Operand) Ev).
Qed.
End Qz30d6.

Module Qz30d7.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qzdb Qz3 Qz1 Qz2d71 Qz18f8 Qz2d72 Qz2d8b Qz2d7d Qz2d8a Qz437 Qzd68 Qz436 Qz46 Qz22 Qzd57 Qz17 Qz2d7a Qz1e2a Qz2ff Qz60f Qz2026 Qz2daa Qz67e Qz7e Qz9ff Qz50 Qz51 Qz18f3 Qz2d89 Qz2dac Qz2d80 Qz18a4 Qz1e72 Qz2d7b Qz18be Qz18bb Qz18ee Qz2d7e Qz1a3 Qzf0b Qz67b Qzd2f Qz1d Qz9ec Qz1830.
Import Qz191 Qz4d1 Qz4d0.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Definition payment_creation_watches {F}(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (seen:word 64->Prop):=
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall a,seen a ->w2n a+8<=w2n packet) /\
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
marked_creation_target t bs tx msg fence first owns /\reg t /\forall a,seen a ->memory t a=memory s a) /\
creation_nonce_children en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen /\ creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen.
Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_watched_for msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
has_word en(strlit "msg")msg ->creation_journal_seed en bs tx log msg fence first owns ->
wrapper_packet_origin start lower child en msg packet ->reached Qz1d.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->
forall target sender (key_region:word 64->N->Prop),let protected:=fun b len=>owns b len \/key_region b len in
gas_cell en msg 32=Word target ->gas_cell en msg 16=Word sender ->
runtime_tables_owning en bs tx msg fence first protected ->
owned_query 20 protected target ->owned_query 20 protected sender ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
payment_creation_watches en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen /\
(forall st,caller_path(child_binding(strlit "process_message"))create_route st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
End Creation.
Theorem payment_watched_registered input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
creation_journal_bounds bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
creation_updates_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
payment_watched_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid val packet stop child owns registered Named (Seed & Names & Env & Zero & Loc & SenderSeed) Origin Root Run Time Room Fit Before Init target sender key_region protected TargetCell SenderCell TargetTables TargetQuery SenderQuery seen. unfold child in Root,Origin,Run.
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target key_region TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len [B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction en bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Path) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->marked_creation_target t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(mark_creation_target_keeps_query en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(RouteRows:forall st,caller_path(child_binding(strlit "process_message"))create_route st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
{ exact((fun s Path Cut=>creation_route_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen s (fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root) Named (proj1(proj1 Seed)) Path Cut (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(state_frame y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce (conj TargetTables(proj2 Init)))). }
assert(Hashed:creation_hashed_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_code_writers en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root) _ Names Bounds Room BeforeSeen _ AwaySeen _ (fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V) KeyEnd _ (or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery)) _).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Visit) Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a [W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(placed_creation_process input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect (or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl)) Zero (ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))) Env (fun a W=>or_intror(or_intror(or_intror(or_introl W)))) AwaySeen Bounds Names RouteRows Replay Opened). }
assert(Calls:creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_hash_publication en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M (declaration_base _ _ _ D) Root _ (Protect _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) _ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
split;[|exact RouteRows].
exact(conj BeforeSeen(conj Mark(conj (forget_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen (fun st=>commit_rows st tx fence) Nonce) Calls))). Qed.
End Qz30d7.

Module Qz30d8.
Import Qz2d73.
Import Base Classical.
Import words.
Import panSem.
Import Qzde9 Qzdc9 Qzdb Qz46.
Import alignment.
Open Scope N_scope.

Import Qz2d71 Qz67e.
Definition creation_payment_field (msg te a:word 64):=
environment_word msg te a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w \/a=(msg+n2w 16)%w.
Definition creation_payment_fields {F}(s:state 64 F)msg te owns:=
empty_creation s msg te /\gas_cell s msg 24=Word(n2w 0) /\
(exists key,gas_cell s msg 32=Word key /\owned_query 20 owns key) /\
creation_placement s msg /\(exists sender,gas_cell s msg 16=Word sender /\owned_query 20 owns sender /\aligned 3 sender /\owns sender 24).
Lemma creation_payment_frame {F}(s t:state 64 F)msg te owns:
creation_payment_fields s msg te owns ->
(forall a,creation_payment_field msg te a ->memory t a=memory s a) ->
creation_payment_fields t msg te owns.
Proof.
intros(E & Zero & (k & Addr & Q) & Loc & src & FromCell & Src) Keep.
split;[apply(empty_creation_frame s t msg te E);intros a W;apply Keep;now left|].
split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact Zero|].
split.
- exists k;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Addr|exact Q].
- split;[exact(creation_placement_keep s t msg (Keep _ (or_intror(or_intror(or_introl eq_refl)))) Loc)|].
exists src;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror eq_refl))));exact FromCell|exact Src].
Qed.

Lemma creation_payment_bounds {F}(s:state 64 F)msg te owns a:
creation_payment_fields s msg te owns ->creation_payment_field msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros Seed [Env|Rest];[exact(environment_word_bounds s msg te a (proj1(proj1 Seed)) Env)|].
destruct(proj1(proj1 Seed))as(Cap & Gap & _).
change(w2n msg+176<=2952790016)in Cap.
destruct Rest as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_payment_open_frame {F}(s t:state 64 F)msg te owns h:
creation_payment_fields s msg te owns ->w2n msg+176<=w2n h ->
table_heap_frame s t h h ->creation_payment_fields t msg te owns.
Proof.
intros Seed Room Frame;apply(creation_payment_frame s t msg te owns Seed).
intros a W;apply(table_older_words _ _ _ _ Frame).
pose proof(creation_payment_bounds s msg te owns a Seed W);lia.
Qed.
End Qz30d8.

Module Qz30d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qz2029 Qzdb Qz3 Qz1 Qz12c7 Qze5 Qz2f0 Qz45b Qz191 Qz17 Qz2d7a Qz4d0 Qz2a3 Qz4d1 Qz2ff Qz2026 Qz2d77 Qz31f Qz7e Qz9ff Qz50 Qz51 Qz1a74 Qz18a4 Qz18a9 Qz2028 Qz1a3 Qz162 Qzde9 Qz189c Qz18ad Qz4b.
Import Qz2d7b Qz30d7.
Import Qz30d8.
Import Qz1a6b.
Open Scope N_scope.

Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation linked s:=(reg s /\caller_table_links s).
Definition payment_creation_mark :=
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->linked s ->
marked_creation_target t bs tx msg fence first owns /\linked t).
Definition payment_creation_nonce :=
(forall s t,reached creation_body entry (discard_call(strlit "increment_nonce")[Var Local(strlit "target")])s ->
marked_creation_target s bs tx msg fence first owns ->linked s ->
evaluate(discard_call(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->lower<=clock t ->linked t).
Definition payment_creation_restore :=
(forall q args s child ls rt r z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
linked call ->caller_table_links z /\epilogue_protected call z).
Definition payment_process_step :=
(forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->reg z ->creation_payment_fields call msg fence owns ->linked z).
Variable watch:word 64->Prop.
Definition payment_creation_install :=
(forall site fin hp len value,reached creation_body entry (function_body guestFn_set_code)site ->
creation_deposit_origin entry msg watch site hp ->has_word site(strlit "code")hp ->has_word site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->linked site ->linked fin).

Theorem payment_creation_flow last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->
global_word entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry Qz2a3.process_body s ->
evaluate(Qz2a3.process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr) ->
has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
creation_payment_fields entry msg fence owns ->(forall a,creation_payment_field msg fence a ->watch a) ->
payment_creation_watches entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
payment_creation_mark ->payment_creation_nonce ->payment_creation_restore ->payment_process_step ->payment_creation_install ->linked entry ->linked last.
Proof.
intros M Run Time Owned Room Empty Place Msg Storage Fields Observed (Before & SavedMark & SavedNonce & (SavedProcess & SavedRestore) & SavedInstall) Mark Nonce Restore Process Install Init.
set(P:=fun s:state 64 F=>linked s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E ((R & W) & Old);split;[split|intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(Old a K))];[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s t E W). }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s (((G & _) & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I ((R & W) & Old);split;[split|];[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)| |].
exact(payment_runtime_frame s t bs tx msg fence first owns _ _ (proj1 R) Fr W).
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(Old a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(proj1(placed_creation_return entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence (fun s=>marked_creation_target s bs tx msg fence first owns) Msg Storage _ _ _ (conj Init(fun _ _=>eq_refl)))).
- intros s v Ms Ps.
destruct(Heap s Ps)as(h & Ptr & A & Lim).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Transfer s _ h Ms);[|apply Names;discriminate|apply Names;discriminate|exact Ps].
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- intros q args Here s child ls rt r z At (L & Old) Enter E Flow.
pose proof(entry_reached creation_body entry q s (strlit "state_restore") args child ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
pose proof(Same s (set_locals ls(dec_clock s))eq_refl(conj L Old))as(Lc & Oc).
destruct(SavedRestore q args s child ls rt r z At Here Enter E Flow ltac:(lia)(proj1 Lc))as(Rz & Keep).
exact(conj(conj Rz(proj1(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia) Lc)))(fun a K=>eq_trans(Keep a K)(Oc a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold has_word in Original,Msg;rewrite Msg in Original;injection Original as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Ms) Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+ destruct(returning_deposit_prefix P child Fr Move Heap Transfer call z ret Ms Active (Same s call eq_refl Ps) E)
as(len & site & done_ & Path & Narg & Small & MsgSlot & Act & ExecInit & Exec & Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(Result:reg done_ /\caller_table_links done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(payment_install_links site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _ (path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I (proj1(proj1 ExecInit))(proj2(proj1 ExecInit))).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex Link.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(reached_return_time _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Bound:w2n msg+176<=w2n hp).
{ pose proof(proj1(proj1(proj1 ExecInit)))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
assert(Origin:creation_deposit_origin entry msg watch x hp).
{ exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _ (conj Bound (proj2 ExecInit))))))))).
unfold has_word;rewrite MsgSlot;exact BoundMsg. }
destruct(Install x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)(conj Rx Link))as(G & C).
exact(conj G(conj C(proj2(SavedInstall x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia) Rx)))). }
exact(conj(conj(proj1 Result)(proj1(proj2 Result)))(fun a K=>eq_trans(proj2(proj2 Result) a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child Fr Move Heap Transfer call z err Ms (conj(Same s call eq_refl Ps)Active) E).
- intros s t Ms Data Dom Byte Named Eval (Ps & Old).
destruct(SavedMark s t Ms Data Dom Byte Named Eval (proj1 Ps))as(_ & _ & Keep).
destruct(Mark s t Ms Data Dom Byte Named Eval Ps)as(Key & Pt);exact(conj(conj Pt(fun a K=>eq_trans(Keep a K)(Old a K))) Key).
- intros s t At Key (Ps & Old) Eval;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(marked_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At) At ltac:(lia) Key (proj1 Ps) Owned Room Before SavedNonce Eval)as(Rt & Keep).
exact(conj(Nonce s t At Key Ps Eval ltac:(lia))(fun a K=>eq_trans(Keep a K)(Old a K))).
- intros s ls rt fr z Path At Enter Name (R & W) Ev.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
pose proof(Same s (set_locals ls(dec_clock s))eq_refl(conj R W))as(Lc & Oc).
destruct(SavedProcess s ls rt fr z Path At Enter Name Ev ltac:(lia)(proj1 Lc) Oc)as(Final & Cells).
exact(conj(Process s ls rt fr z Path At Enter Name Ev ltac:(lia) Lc Final
(creation_payment_frame entry (set_locals ls(dec_clock s)) msg fence owns Fields (fun a K=>Oc a(Observed a K))))(fun a K=>eq_trans(Cells a K)(Oc a K))).
Qed.
End Registration.
End Qz30d9.

Module Qz30da.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma payment_root_finish(s t:state 64 F):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(root_finish,s)=(None,t) ->G s ->G t.
Proof.
intros M Owned Room Run (Reg & Links);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|exact(payment_runtime_frame s t bs tx msg fence first owns hp hp (proj1 Reg) Heap Links)].
apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.

Theorem payment_driver_active(s t:state 64 F)rv lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
(~settled_root_entry s ->~matched_empty_root s ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Initial Sites Run Cut.
assert(Same:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W). }
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(classic(settled_root_entry s))as[Stopped|More].
{ destruct(proj2(finished_root_result s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(Same s t E (proj1 Initial)).
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
exact(Same fin t Back(payment_root_finish ep fin Me Owned Room Root (Same s ep E(proj1 Initial)))). }
destruct(classic(matched_empty_root s))as[Ready|Other].
2:{ exact(payment_driver_return bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t rv lower M Owned Room Initial (Sites More Other) Run Cut). }
refine(proj2(matched_empty_root_driver s t rv k G M Ready Run Work Same _ _ (proj1 Initial))).
- intros x y Mx Root;exact(payment_root_finish x y Mx Owned Room Root).
- intros en last err v Eq Arg Body (Re & W).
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
split;[|exact(payment_runtime_frame en last bs tx msg fence first owns hp hp (proj1 Re) Frame W)].
refine(registered_table_heap_frame en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
Qed.
End Driver.
End Qz30da.

Module Qz30db.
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
Import Qz18a0 Qz454 Qz3 Qz2049 Qz2df Qzef8 Qz34d Qz45b Qz17 Qz2ff Qz3c Qz1911 Qz7e Qz50 Qz2e8f Qz3020 Qz13e8 Qz18a4 Qz18a9 Qz5 Qz458 Qz8c Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.
Local Abbreviation move:=(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).

Lemma payment_child_catch s t:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(child_catch,s)=(None,t) ->L s ->L t.
Proof.
intros Ms Owned Room Run (R & ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
pose proof(exception_stack_placement en u ev rec err rv Ms Bz Ez Fr Cz Gap Sz eq_refl Body)as Su.
destruct(exception_catalog_footprint en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Wu).
pose proof(proj1 (proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split.
- exact(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s (set_locals(locals s)u) hp
Ms Owned Room Dom Byte Ptr Keys (fun p B=>Wu p ltac:(lia)) R).
- exists ev,rec;exact(conj Fr(conj Low(conj Gap Su))).
Qed.

Definition payment_finish_body (ep:state 64 F) lower:=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->L z.

Lemma payment_child_arm ep t lower:
mapped ep ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
G ep ->payment_finish_body ep lower ->L t.
Proof.
intros M Own Room Arm Cut (Reg & Links) Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
assert(Ge:G en).
{ split;[exact(registered_message_frame ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Reg)|exact(caller_table_links_frame ep en Entry Links)]. }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z (leave_local ep u(strlit "err2")) Exit (Body en _ z Here Edge Entry Ret Logic.I ltac:(lia) Ge)).
- apply(move last (leave_local ep u(strlit "err2")) End).
exact(payment_child_catch h last (path_mapped _ _ _ _ M Caught) Own Room Hand
(move z h H (Body en _ z Here Edge Entry Throw eq_refl ltac:(lia) Ge))).
Qed.
End Driver.
End Qz30db.

Module Qz30dc.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6b5 Qzdb Qze58 Qz46 Qz11fa Qzefa Qz170c Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz1175 Qzd66 Qz889 Qze55 Qze1d Qz189c.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Lemma payment_cold_growth {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->
caller_table_links s ->caller_table_links t.
Proof.
intros(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Cold Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold heap_ptr_at in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
truncate_row t top r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item (in_or_app _ _ _ (or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(widen_truncate_row t hp top r Grow);apply(truncate_row_segments s t hp r Tr Dom Byte).
intros x len a Seg C;apply Cold;right;right;right;exists r,x,len;auto. }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Cold;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists top,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists top,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cold;[exact Val|]].
left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb) Wb).
Qed.

Lemma payment_cold_links {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall k,FLOOKUP(globals t) k=FLOOKUP(globals s) k) ->memaddrs t=memaddrs s ->be t=be s ->
caller_table_links s ->caller_table_links t.
Proof.
intros L Cold Keys Dom Byte.
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
refine(payment_cold_growth s t bs tx msg fence first hp hp old fresh warm owns L Cold _ (N.le_refl _) _ _ Dom Byte);
unfold heap_ptr_at;now rewrite Keys.
Qed.
End Qz30dc.

Module Qz30dd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz72 Qz3 Qz1 Qz2bc Qze5 Qzd8a Qz17 Qz2ff Qz7e Qz30dc Qz18a4 Qz1b3f Qz1914 Qz170c Qz5 Qz1ad8 Qz162 Qz189c.
Open Scope N_scope.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).


Local Opaque evaluate guest_table guestAst.

Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.






End Merge.
End Qz30dd.

Module Qz30de.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6b5 Qzdb Qz3 Qz2a5 Qz46 Qz11fa Qz17 Qz1c2f Qz10 Qzefa Qz202b Qz18a4 Qz170c Qz5 Qz67b Qz9fd Qzc Qz6b0 Qz162 Qz1175 Qzd66 Qz889 Qze55 Qze1d Qz189c.
Open Scope N_scope.

Import Qz30dc.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).


End Rollback.
End Qz30de.

Module Qz30df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz95d Qz1 Qz12c7 Qz2b2 Qze5 Qz11f3 Qz11f4 Qz7f Qzd8a Qz45b Qz17 Qz1210 Qzed4 Qz10 Qz945 Qz196 Qz7e Qz30dc Qz1a73 Qz2020 Qz18a4 Qz1969 Qz11f2 Qz170c Qzdea Qz5 Qz67b Qz13ac Qzc Qz162 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Lemma payment_reused_retdata(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->caller_table_links t.
Proof.
intros M Room Ev Fr Arg Cap Dst NZ Fits (After & Bounds & Separated & Catalog) Run (Tables & Original) Links.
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
destruct Tables as(h & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first h old fresh warm owns)in L.
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
refine(payment_cold_links s t bs tx msg fence first hp old fresh warm owns L _ Keys Dom Byte Links).
intros a [B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I))))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
- pose proof(Separated hp old fresh warm Ptr Block Tx Warm Gr r(in_or_app _ _ _ (or_introl I)) b n0 Seg)as Far.
unfold segment_apart in Far;destruct Far;[right|left];lia.
Qed.

Theorem payment_finish_retdata(x z:state 64 F) args body ls rt r ev:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
active_child x ev ->frame_record ev ->empty_word x ->
Qz7e.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(forall len cap,has_word call(strlit "n")len ->eval call(gas_load(strlit "ev")216)=Some(ValWord cap) ->
len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(gas_load(strlit "ev")144)=Some(ValWord dst) /\
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->reg call /\caller_table_links call ->reg z /\caller_table_links z.
Proof.
intros M Owned Room Ev Fr Ew Enter call Reuse Run Flow (Reg & Links).
split.
- exact(proj1(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (fun _=>False) x z args body ls rt r ev M Owned Room ltac:(intros a Bad;destruct Bad) Ev Fr Ew Enter Reuse Run Flow Reg)).
- destruct Ew as(empty & Empty).
pose proof(proj1 Reg)as(hp & os & fs & warm & Layout).
change(owned_rollback_layout call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & Gr & _).
pose proof(ep_entry_body x _ args body ls rt (proj1 M) Enter)as B.
assert(Decl:ep_bodyof(strlit "set_retdata")=function_body guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qz13ac.entry_sok x _ args _ ls rt (proj1 M) Enter (strlit "n") One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(shaped_one val Shape)as(len & ->).
destruct(quiet_call_finishes_as_return x z (strlit "set_retdata") args (function_body guestFn_set_retdata) ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Arg:has_word call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(decide(len=n2w 0))as[->|Nonzero].
+ destruct(clear_return_footprint call z ev empty rv Arg Ev Empty Run)as(G & W).
refine(payment_links_packet call z bs tx msg fence first hp hp owns packet bytes (proj1 Reg) Ptr _
(N.le_refl _) Room (or_introl Owned) _ _ Dom Byte _ Links).
* unfold heap_ptr_at;now rewrite G.
* now rewrite G.
* now rewrite G.
* intros a Low _;apply W;apply Away;change(w2n hp<=scratchStart)in Max;lia.
+ destruct(active_frame_read call ev 216 M Fr Ev ltac:(lia) eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst & Dst & Area).
exact(payment_reused_retdata call z ev dst cap len rv M Room Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run Reg Links). }
pose proof(returned_retdata_body_length call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(fresh_retdata_body call z ev hp len cap rv (proj1 M) Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia) Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=grown_retdata_heap hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
refine(payment_links_packet call z bs tx msg fence first hp top owns packet bytes (proj1 Reg) Ptr _ ltac:(lia) Room
(or_introl Owned) _ _ Dom Byte (fun a Bound _=>Keep a Bound) Links);unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
Qed.
End Retdata.
End Qz30df.

Module Qz30e0.
Import Qzefc Qzf0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz454 Qz12c7 Qz195b Qz17b9 Qz34d Qz1c5 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz45f Qz17 Qzee1 Qzed4 Qz2ff Qz1911 Qz31f Qz7e Qz9ff Qz461 Qz50 Qz51 Qz30db Qz2e8f Qz18a4 Qz1a3 Qz5 Qz1958 Qz123d Qz2b7 Qz189c.
Import Qz195e Qz1233 Qz100d Qz1c2b Qz1ea0 Qz288c.
Import Qz2e8b Qz2e8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz30dd Qz2e8a Qz1b3f Qz1d.
Import Qz3 Qz1 Qz1709 Qz202b Qz30de Qz2020 Qz30df Qz1960 Qz945 Qz1964.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let step:=fun s t=>G s ->G t.
Lemma payment_scratch_step (p:prog 64) x y o:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M Owned Room (Keys & Words) E R.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
exact(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
M Owned Room Dom Byte Ptr Keys (fun p B=>Words p ltac:(lia)) R).
Qed.

Definition payment_restores (root:prog 64)(start:state 64 F) lower:=
forall site args x body ls rt r z,reached root start site x ->calls_here site(strlit "state_restore")args ->
Qz7e.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.

Definition payment_rollback_post (call z:state 64 F) :=
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,has_word call(strlit "child")kid /\frame_record kid /\
child_access_rows call h kid ac sk /\child_message_links call kid msg /\G z.

Definition payment_merge_post (z:state 64 F) (call:state 64 F) :=
G z /\forall a,w2n a+8<=w2n tx ->memory z a=memory call a.

Definition payment_other_finish (r:option(result 64)) (x call z:state 64 F) (f:funname) (args:list(exp 64)):=
if bool_decide(f=strlit "set_retdata") then
G call ->exists ev,active_child x ev /\frame_record ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->
G call ->payment_rollback_post call z
else if bool_decide(f=strlit "incorporate_child_on_success") then
G call ->exists parent,active_child call parent /\frame_record parent /\(~empty_merge_input call parent ->
payment_merge_post z call)
else if bool_decide(f=strlit "create_finish") then
G call ->exists child,active_child call child /\frame_record child /\
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets call bs tx msg fence first child)
else step call z.

Lemma payment_other_step initial site x body ls rt f args r z lower:
mapped initial ->reached Qz1d.entry_call initial site x ->calls_here site f args ->lower<=clock z ->
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->empty_word x ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_publications call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns body ->payment_other_finish r x call z f args ->step call z.
Proof.
intros M0 Visit SiteName Time Mx Owned Room Empty Enter call Body End All Site R.
unfold payment_other_finish in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(payment_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x z args body ls rt r ev Mx Owned Room Active Placed Empty Enter _ Body End R).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(Qz1417.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+ apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(payment_scratch_step _ call z _ Mx Owned Room (matched_access_frame call z child rv Mx Ch Ac St Body) Body R).
* destruct(Site Different R)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Post);exact Post.
+ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ destruct(bool_decide(f=strlit "create_finish"))eqn:Create;[|exact(Site R)].
apply bool_decide_spec in Create;subst f.
destruct(Site R)as(child & Active & Placed & Publish).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(payment_child_deposit call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z child r
Mx Owned Room Active Placed Publish All Body End Time R). }
apply bool_decide_spec in Success;subst f.
destruct(Site R)as(parent & Active & Placed & Nonempty).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") args body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
destruct(classic(empty_merge_input call parent))as[Zero|Other].
2:{ exact(proj1(Nonempty Other)). }
exact(payment_scratch_step _ call z _ Mx Owned Room
(proj1(empty_registered_merge call z parent rv Mx Active Placed Zero Body)) Body R).
Qed.

Definition payment_finish_writers(en:state 64 F) lower :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>f<>strlit "state_restore" ->f<>strlit "create_finish" ->payment_other_finish r x call z f args
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem payment_finish_effects(initial en z:state 64 F) r lower:
mapped initial ->reached Qz1d.entry_call initial Qz34d.finish_body en ->
mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->payment_restores Qz34d.finish_body en lower ->
payment_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qz34d.finish_body ->payment_finish_frames en bs tx msg fence first ->payment_finish_writers en lower ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation) Calls Run Flow Cut Init.
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _ (conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qz1233.preserves_lexical_phrase Qz34d.finish_body en P Qz34d.finish_body).
{ refine(lexical_finish_effects Qz34d.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(payment_scratch_step _ x y o Mx Owned Room _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(payment_scratch_step _ x y o Mx Owned Room _ E).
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
- right;destruct(decide(f=strlit "state_restore"))as[->|Diff].
+ exact(Restore site args x body ls rt o y At Here Enter Body End (Time _ _ _ _ Inside Body)).
+ assert(Other:payment_other_finish o x (set_locals ls(dec_clock x)) y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
exact(payment_other_step initial site x body ls rt f args o y lower M0
(reached_trans _ _ _ _ _ _ Root At) Here (Time _ _ _ _ Inside Body) Mx Owned Room
(reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Body End
(payment_publications_reach en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qz34d.finish_body body _ Inside All) Other). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(payment_scratch_step body (set_locals ls(dec_clock x)) y o Mx Owned Room
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (lr0 _ _)(Intro en M Init) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
Definition payment_finish_inputs (ep:state 64 F) lower:=
forall en r z,reached child_arm ep Qz34d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz34d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
payment_finish_writers en lower /\driver_stack_placed z.

Theorem payment_finish_from_sites initial a ep lower:
mapped initial ->reached Qz1d.entry_call initial frame_finish_select a ->
mapped a ->empty_word a ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached frame_finish_select a child_arm ep ->payment_restores child_arm ep lower ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
(forall en,state_frame en=state_frame ep ->payment_finish_frames en bs tx msg fence first) ->payment_finish_inputs ep lower ->
payment_finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M0 Root M Empty Owned Room Arm Restore All Frames Sites en r z Here Edge Entry Run Flow Time Ge.
destruct(Sites en r z Here Edge Entry Run Flow Time Ge)as(Writers & Stack).
split;[|exact Stack].
pose proof(reached_trans _ _ _ _ _ _ Arm Here)as At.
refine(payment_finish_effects initial en z r lower M0 (reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ M At)
(reached_global_word _ _ _ _ _ At Empty) Owned Room _
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm _ _ Here All) (Frames en Entry) Writers Run Flow Time Ge).
intros site args x body ls rt o y Hit.
exact(Restore site args x body ls rt o y (reached_trans _ _ _ _ _ _ Here Hit)).
Qed.
End Body.
End Qz30e0.

Module Qz30e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz454 Qz455 Qz456 Qz1 Qz1a83 Qz44c Qz1bf Qz1c5 Qz17 Qz4d0 Qz2a3 Qz2ff Qz1911 Qz7e Qz30d9 Qz2e8f Qz30da Qz2d9a Qz18a4 Qz18a9 Qz2d7b Qz1a3 Qz5 Qz189c.
Import Qz30e0 Qz2e8a Qz1972.
Import Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_child_sites(s:state 64 F)lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->epilogue_protected a ep ->
reached frame_finish_select a child_arm ep ->
payment_restores bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ep lower ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->L b).

Theorem payment_driver_children entry s lower watch:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached creation_body entry driver s ->
creation_restore_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
payment_creation_restore entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ->
payment_publications entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body ->
payment_child_sites s lower ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Root Save Restore All (Child & Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin (Ga & Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(finish_branches_root a b Done E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
assert(Post:G ep /\epilogue_protected a ep).
{ refine(epilogue_restore_frame a ep (fun s=>G s /\epilogue_protected a s) lower (proj1 Ma) _ _ Epi Time (conj Ga(epilogue_frame _ _ eq_refl))).
- intros x y Q ((Rx & W) & Px);split;[|exact(epilogue_trans a x y Px(epilogue_frame x y Q))].
split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Rx)|].
exact(caller_table_links_frame x y Q W).
- intros q args x body ls rt v z Visit Here Enter call Eval Tz (Gc & Pc).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ (done_epilogue_site a Done)Visit)))as Hit.
destruct(Restore q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz Gc)as(Lz & Pz).
split;[|exact(epilogue_trans a call z Pc Pz)].
split;[exact(proj1(Save q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz (proj1 Gc)))|
exact Lz]. }
destruct Post as(Ge & Protected).
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- split;[|left;exact(root_finish_clears_go ep b Run)].
exact(payment_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b
(mapped_preserved _ _ _ _ Epi Ma) Owned Room Run Ge).
- apply(Child a b At Done E Cut Origin (conj Ga Sa) ep Epi Kind Arm Ge Protected Path).
2:{ exact(payment_publications_reach entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body _ _
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path)) All). }
intros q args x body ls rt r z Visit Here Enter call Eval Flow Tz Gc.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)))as Hit.
split;[exact(proj1(Save q args x body ls rt r z Hit Here Enter Eval Flow Tz (proj1 Gc)))|
exact(proj1(Restore q args x body ls rt r z Hit Here Enter Eval Flow Tz Gc))].
Qed.
End Driver.
End Qz30e1.

Module Qz30e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz217e Qz20c9 Qz1f55 Qz1427 Qz2f5 Qz437 Qz13ce Qz436 Qz1bf Qz1c6 Qzd8a Qz113c Qz13c1 Qz2069 Qzf43 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz62f Qz1911 Qz7e Qz50 Qz13e8 Qz1a3 Qz5 Qz1d Qz1a33 Qz162 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma payment_memory_interval input ctxt s0 k head pre s t lower v hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->reached driver head frame_dispatch_call s ->
Qzf43.driver_prefix head pre ->lower+1<=clock pre ->state_frame s=state_frame pre ->
banked_buffer_head start pre ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank H Lim (child & r & Fr & Lo & Gap & E' & R' & _) Kind Fetch Call.
pose proof(declaration_base guestAst _ s0 D)as Base.
destruct Bank as(ev & rec & tail & root & stack & X0 & _ & _ & _ & _ & Buf0 & _).
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as A.
assert(Arena:guest_arenas s)by(change(guest_arenas(state_frame s));now rewrite Eq).
assert(X:executing_stack_state s ev rec)by(change(executing_stack_state(state_frame s)ev rec);now rewrite Eq).
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);now rewrite Eq).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1 X)as(E & R & _);unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(memory_read_interval input ctxt s0 k s t v ev rec hp D Site Kind (keccak_ready_at_dispatch start s M Base Site)
Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St & Keys & W).
destruct memory_route_keys as(KT & KF & KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+ exact(Keys key I).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(frame_dispatch_call,s)(proj1 Ms)KA _ _ Call).
+ exact(run_keeps_key _ _ (proj1 system_account_index_name)(frame_dispatch_call,s)(proj1 Ms)KF _ _ Call).
- exact W.
Qed.
End Qz30e2.

Module Qz30e3.
Import Qz30d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz21c2 Qzd62 Qz3 Qz18f8 Qzd68 Qz436 Qz1bf Qz22 Qz17 Qz2ff Qz60f Qz1911 Qz7e Qz9ff Qz301f Qz30d5 Qz30d6 Qz301e Qz2d9a Qz2d90 Qz18a4 Qz18be Qz1a3 Qz5 Qzd2f Qz1d Qz9ec Qz1830 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem payment_balance_hit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) root site a b (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start root site ->reached Qz1d.entry_call start root site ->
reached root site frame_dispatch_call a ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->w2n op=71 ->balance_target_owned owns a ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let live:=fun x=> (registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links x) /\driver_stack_placed x in
live a ->live b.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time live Live.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct Live as(Ga & ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
refine((fun out=>conj(proj1 out)(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap(proj2 out)))))))
(payment_balance_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec a b current target
(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Route)) Fr Small Gap Owned Room Fetch Fit Link Field _ (conj Ga St) E)).
intros x z v Here Name ((R & Prev) & Stack) Run.
assert(Cut:lower<=clock z)by(pose proof(reached_return_time _ _ _ _ Here)as T;rewrite E,Run in T;exact(N.le_trans _ _ _ Time T)).
pose proof(reached_trans _ _ _ _ _ _ Route Here)as Get.
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out & A & V);exists out;exact(conj A(reached_trans _ _ _ _ _ _ V Get)). }
split.
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v
D U P Nib Sponge Bl Floor Arr O To Run Cut Room Sub (ex_intro _ target(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first owns target (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- exact(output_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v target ev rec
D U P Nib Sponge Bl Arr Floor O To Fr Gap Stack Run Cut Room Sub Name Query R).
Qed.
Theorem payment_balance_key_frame input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) root site a b (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start root site ->reached Qz1d.entry_call start root site ->
reached root site frame_dispatch_call a ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->w2n op=71 ->balance_target_owned owns a ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
(registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links a) /\driver_stack_placed a ->
preserves_regions a b bs tx msg fence first.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live.
refine(payment_read_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns a b Live _).
intros wide Incl Init.
refine(payment_balance_hit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room (fun p len H=>Incl p len(Sub p len H))
KeyEnd Geo Fetch Byte _ E Time Init).
intros ev Active.
destruct(Identified ev Active)as(current & target & Fit & Link & Field & Small & Q).
exists current,target;split;[exact Fit|split;[exact Link|split;[exact Field|split;[exact Small|]]]].
intros addr Word;destruct(Q addr Word)as(p & len & R & C).
exists p,len;exact(conj(Incl p len R)C).
Qed.
End Qz30e3.

Module Qz30e4.
Import Qz30d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd62 Qz454 Qz3 Qz455 Qz1 Qzd68 Qz44c Qz436 Qz1bf Qz1c5 Qzd8a Qz22 Qz190c Qz17 Qz2a3 Qz2ff Qz60f Qz1911 Qz7e Qz9ff Qz301f Qz30d5 Qz30d6 Qz30e1 Qz2d9a Qz2d90 Qz18a4 Qz18be Qz1a3 Qz51 Qzdb Qz5 Qz1d Qz2cd Qz1830 Qz189c.
Import Qz3020 Qz301c Qzd2f Qz2095.
Import Qz301b Qz18f8.
Import Qz301d Qz9ec.
Import Qz2e8f Qz30db Qz30e0.
Import Qz30e2 Qz20c9 Qz2094 Qz1f55 BBCopy Qz1414 Qz1bbf Qzf43 Qzf Qz1c6 Qz50.
Import Qz2e8c.
Import Qz30e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_residual_sites(start s:state 64 F)lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
(exists pre,Qzf43.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\banked_buffer_head start pre /\
payment_created_head pre bs tx msg fence first) /\
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower) /\
(~List.In(w2n op)packet_writers ->
(exists pre,Qzf43.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\banked_buffer_head start pre) /\
((w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) ->copy_ready a) /\
((w2n op=82 \/w2n op=83) ->forall ev,active_child a ev ->store_range_check(memory a)ev=true))).

End Driver.

Theorem payment_balance_sites input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) root site head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start root site ->reached Qz1d.entry_call start root site ->
reached root site driver head ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->balance_target_owned owns head ->
payment_residual_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns start head lower ->
payment_child_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns head lower.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Head Room Sub KeyEnd Geo EmptyHead TargetHead (Finish & Other).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Head))as Mhead.
split.
{ intros a b At Done E Cut Origin Start ep Epi Kind Arm Ge Protected Path Restore All.
destruct(Finish a b At Done E Cut Origin Start ep Epi Kind Arm Ge)as((pre & _ & _ & _ & Same & Bank & Seed) & Calls).
pose proof(payment_finish_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns start a ep lower
M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Head At)) (path_mapped _ _ _ _ Mhead At) ltac:(destruct Start as(_ & ev & rec & Fr & Small & Gap & Ev & Cur & Empty & _);exact Empty)
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room Path Restore All
(fun en Entry=>payment_finish_head start pre a ep en bs tx msg fence first
(proj1(path_mapped _ _ _ _ Mhead At)) Same Bank Seed Epi Kind Entry Protected) Calls)as Body.
pose proof(mapped_preserved _ _ _ _ Epi (path_mapped _ _ _ _ Mhead At))as Mep.
pose proof(payment_child_arm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ep b lower
Mep (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room Arm Cut Ge Body)as End.
exact(conj(proj1 End)(or_intror End)). }
intros a b op At Fetch No E Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Route.
destruct(classic(read_arithmetic op))as[Ar|NotAr].
{ exact(payment_arithmetic input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns a b op
D M0 (reached_trans _ _ _ _ _ _ Root Route) Ar Fetch E Digit
ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) Bl Floor Arr Live). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(payment_blockhash bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns start a b
M0 (reached_trans _ _ _ _ _ _ Root Route) Fetch E (fun x len X=>Sub x len(or_introl X)) Geo Live). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(payment_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)
D M0 (reached_trans _ _ _ _ _ _ Root Route) Fetch E (fun x len X=>Sub x len(or_introl X)) KeyEnd Geo Live). }
pose proof(pending_read_byte a op NotAr Hash Temp No)as Cases.
assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
destruct(classic(w2n op=71 /\balance_target_owned owns a))as[(Byte & Identified)|Missing].
2:{ assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Different:memory_globals a<>memory_globals head).
{
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
assert(Active:forall ev,active_child a ev ->active_child head ev)by(unfold active_child;now rewrite Gl).
destruct Live as(_ & ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
destruct(Other a b op At Fetch No NotAr Hash Cases Missing Operands Different E Time Origin Live)as(Write & Read).
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ exact(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns a b op lower Fetch
(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Route)) (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room
(Write Writer) E Time Live). }
destruct(Read Reader)as((pre & Prefix & On & Cut & Eq & Bank) & Copy & Store).
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C(Copy C))|right;right;right;right;exact(conj S(Store S))].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
refine(payment_key_window input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)
D M0 (reached_trans _ _ _ _ _ _ Root Route) _ E (fun x len X=>Sub x len(or_introl X)) KeyEnd Geo Live).
intros hp Ptr Max Stack.
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M0 U P
(reached_trans _ _ _ _ _ _ Root Head) At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(Post & Keys & W).
split;[exact Post|split;[exact Keys|]].
intros addr Low _ End;apply W;lia. }
exact(payment_balance_hit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live).
Qed.
End Qz30e4.

Module Qz30e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz1ace Qz2082 Qz2083 Qz2510 Qzf0a Qzdb Qz1b96 Qz17c2 Qzd91 Qz1c6 Qzd8a Qz31c Qz1ba0 Qz13c1 Qz1bab Qzf43 Qzf Qz2a3 Qz2ff Qz7e Qz1a3 Qzd6c Qz5 Qz2c73 Qz1d Qz2084 Qz1b97.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Reuse the driver's child rows and stack, replacing only the root tables.
   The existential message in the general driver seed need not equal msg. *)
Lemma receipt_warm_root (head:S) bs pl rows n bo arr tx log builder msg fence first :
runtime_message_tables head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,active_child head child ->child_message_links head child msg) ->
forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
active_warm_driver bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(ev & rec & a & b & Fr & Lo & Gap & Stack & _ & Rows & _).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.

Theorem receipt_warm_driver input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
bb_aw_head start lower ->startup_cb start lower ->reached Qz1d.entry_call start driver head ->
runtime_message_tables head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,active_child head child ->child_message_links head child msg) ->
forall pre,Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower<=clock pre ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head pre Past));lia).
destruct(Awh head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & _).
pose proof(receipt_warm_root head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_driver_startup_frame start head C0 At)as(x & y & _ & Cy & Rx & Sy & Fr).
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first head y (eq_sym Fr) Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia) bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin & Oth).
apply(active_warm_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock pre) pre eq_refl).
refine(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(reached_trans _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(extended_swap_active_warm s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)arithmetic_warm_bytes))as[Ar|Nar].
{ exact(initialized_arithmetic_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(initialized_tload_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(warm_residual_member s op Res)as R0.
apply in_after_addmod;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];
intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End Qz30e5.

Module Qz30e6.
Import Qz3033.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qzd6b Qz1ace Qz2082 Qz2083 Qz21c2 Qz20c9 Qz2094 Qz242d Qz2640 Qz1f55 Qzdb Qz437 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz22 Qz31c Qz13c1 Qz2ed3 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz457 Qz60f Qz62f Qz10 Qz1911 Qz7e Qz2fe0 Qz3023 Qz2e8d Qz2fff Qz3000 Qz3060 Qz1a3 Qzd6c Qzf0b Qz5 Qz1181 Qz1d Qzc Qz9ec Qz2f5e Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1a54 Qz30e5 Qz2c73 Qzf0a Qz18f8 Qz22b1 Qz1ebf.
Import Qz302c Qz3031 Qz2e3.
Definition receipt_creation_bindings {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first.
End Qz30e6.

Module Qz30e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1f46 Qz1f56 Qz1f55 Qz13d3 Qz1c5 Qz1c6 Qz113c Qzf43 Qzf Qz2a3 Qz2c4 Qz60f Qz10 Qz1ffd Qz1fed Qz1ecd Qz1b2a Qz7e Qz2e8d Qz1e18 Qz5 Qz1fcf Qz1d Qzc.
Import Qz2e8e.
Import Qz2e91 Qz2ecd Qzf0b Qz463.
Import Qz436.
Import Qz1c41 Qz2ea6 Qz2ea4 Qz2ea3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.


Lemma packet_prefix_lift {F}(P:state 64 F->Prop) head x:
live_history P head x ->live_history (fun u=>P u /\live_history P head u) head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run (conj La H) _).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_packet {F}(start:state 64 F) bs tx msg fence first x:=
packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x.

(* Prove buffer placement on a prefix once its packet floors are known.
   The packet step calls this only for the already completed prefix. *)
End Qz30e7.

Module Qz30e8.
Import Qzdb.
Import Qz3041 Qz2640.
Import Qz30c6.
Import Qz30c7 Qz2e9d.
Import Qz30d2.
Import Qz30c3 Qz2f8b.
Import Qz2ecd.
Import Qz3040.
Import Qz3033 Qz2e91 Qz2c4 Qz463.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import BBCopy Qz2094 Qz2095 Qz1f55 Qz454 Qz455 Qz1 Qz44c Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf43 Qzf Qz2a3 Qz1911 Qz7e Qz51 Qz30e4 Qz2e93 Qz2e8f Qz30e0 Qz2e8d Qz3020 Qz2d9a Qz18a4 Qz5 Qz1d Qz2cd Qz1414 Qz189c.
Import Qz2e8e.
Import Qz2e94 Qzf0b Qzd2f.
Import Qzd6b Qzd62 Qz18f8 Qz9ec.
Import Qz436 Qz2e95.
Import Qz2e96 Qz2e97 Qz18a9 Qz18a0 Qzef9 Qz50.
Import Qz2fff.
Import Qz3001.
Import Qz3021 Qz17.
Import Qz3023 Qz3024 Qz3019 Qz1a3.
Import Qz30e6 Qzf0a Qz3031.
Import Qz30e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition target_history {F}(Live:state 64 F->Prop) head bs msg x:=
payment_history Live head x /\target_stack head bs msg x.

Definition payment_active_head {F}(start head:state 64 F) bs pl rows n bo arr tx log buf msg fence first (Live:state 64 F->Prop) x:=
(banked_buffer_head start x /\payment_key_stack bs tx msg fence first x) /\
payment_packet start bs tx msg fence first x /\(target_stack head bs msg x /\gas_cell x msg 32=gas_cell head msg 32) /\
(Qzf43.driver_prefix head x ->Live x ->forall a,state_frame a=state_frame x ->
receipt_journal a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).

Definition payment_startup {F}(start:state 64 F) (lower:N) :=
forall head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop),
let Live:=fun s:state 64 F=>(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s) /\driver_stack_placed s in
reached Qz1d.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(forall child,active_child head child ->child_message_links head child msg) ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
payment_meter_origin head lower Live ->
(packet_writer_regions head (lower+1) bs tx msg fence first Live /\
receipt_packet_cases start head (lower+1) bs tx msg fence first Live pl rows n bo arr log buf /\
load_packet_site start head (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(fun x=>payment_history Live head x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) /\
target_edges start head (lower+1) bs tx msg fence first (payment_history Live head) pl rows n bo arr log (BuilderKeyBuffer buf)) ->
(receipt_creation_bindings start head (lower+1) bs tx msg fence first (payment_history Live head) ->
payment_creation_keys start head (lower+1) bs tx msg fence first (target_history Live head bs msg)) /\
(((payment_ready_effects start head (lower+1) bs tx msg fence first (target_history Live head bs msg) ->
payment_writer_keys start head (lower+1) bs tx msg fence first (target_history Live head bs msg)) ->
payment_after_rejection start head (lower+1) bs tx msg fence first (target_history Live head bs msg)) ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_iteration_sites(start s:state 64 F)lower :=
payment_meter_origin s lower L /\
(receipt_packet_cases start s (lower+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L) /\
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Lemma payment_pass (start s:state 64 F) lower:
code start=guest_table ->reached Qz1d.entry_call start driver s ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_meter_origin s lower L ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
packet_writer_regions s (lower+1) bs tx msg fence first L.
Proof.
intros Code At Empty M Own Room Target Balance Fuel Dispatch.
pose proof(payment_writer_at_origin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower
M Own Room Empty Target Balance Dispatch)as Regions.
assert(Pass:packet_writer_regions s (lower+1) bs tx msg fence first L).
{ intros x Past On Time Lx Hist a u op Eq Here Fetch No Writer Call BoundU.
assert(Copy:(w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a).
{ intro Need;exact(proj1(payment_dispatch_ranges start a x Code
(reached_trans _ _ _ _ _ _ At Here) Eq (Fuel x Past On ltac:(lia) Hist a op Eq Here Fetch (or_intror Need)))). }
split;[|exact Copy].
refine(Regions a u op Here Fetch No Writer Call ltac:(lia)
(ex_intro _ x (conj Past(conj On(conj Time(conj Eq Hist)))))
(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a Eq Lx) _).
revert Copy Writer;generalize (w2n op);clear - a;intros v Copy Writer.
unfold payment_light_writer.
destruct(classic(v=60 \/ List.In v log_bytes))as[Special|Ordinary].
- specialize(Copy Special);tauto.
- cbn in Writer,Ordinary|-*;intuition congruence. }
exact Pass.
Qed.

Lemma payment_iteration_heads (start s:state 64 F) lower:
payment_startup start lower ->code start=guest_table ->reached Qz1d.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_meter_origin s lower L /\
(receipt_packet_cases start s (lower+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L) /\
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance (Fuel & Move & Step) Dispatch.
destruct Move as(Packet & Access).
destruct(access_at_dispatch start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L At
ltac:(pose proof(proj1 Geo);lia)
(fun x H=>runtime_subset x bs tx msg fence first _ owns (proj1(proj1(proj1 H))) Sub) Access)as(LoadAt & Edges).
pose proof(payment_pass start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
destruct(Seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Links0 Initial Fuel (conj Pass (conj Packet (conj LoadAt Edges))))as(Build & Prefix).
pose proof(payment_origin_sites start s lower bs tx msg fence first L Fuel)as OldMeter.
assert(Meter:payment_meter_sites start s (lower+1) bs tx msg fence first (target_history L s bs msg)).
{ intros x y j Past On Run Next Lx Ly;exact(OldMeter x y j Past On Run Next (proj1 Lx) (proj1 Ly)). }
pose proof(payment_creation_keys_sound start s (lower+1) bs tx msg fence first (target_history L s bs msg)
(fun y H=>ex_intro _ owns (proj1(proj1(proj1(proj1(proj1 H)))))) Meter (Build Step))as Other.
pose proof(payment_frame_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower (target_stack s bs msg)
M Own Room Empty Target Balance
Dispatch Other)as Ready.
assert(Reduce:(payment_ready_effects start s (lower+1) bs tx msg fence first (target_history L s bs msg) ->
payment_writer_keys start s (lower+1) bs tx msg fence first (target_history L s bs msg)) ->
payment_after_rejection start s (lower+1) bs tx msg fence first (target_history L s bs msg)).
{ intro Lift;exact(payment_metered_keys start s (lower+1) bs tx msg fence first (target_history L s bs msg) Meter (Lift Ready)). }
exact(Prefix Reduce).
Qed.

Lemma payment_iterations_sound (start s:state 64 F) lower:
payment_startup start lower ->code start=guest_table ->reached Qz1d.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_iteration_sites start s lower ->
payment_residual_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance (Fuel & Move & Step & Finish & Dispatch).
pose proof(payment_iteration_heads start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance (conj Fuel(conj Move Step)) (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (previous_payment_origin _ _ _ _ O)))as Heads.
split.
- intros a b A Done E Time Origin Live ep Ep Kind Arm Ge.
split;[|exact(Finish a b A Done E Time Origin Live ep Ep Kind Arm Ge)].
destruct Origin as(pre & Past & On & Cut & Same & History).
destruct(Heads pre History On Cut)as((Bank & Keys) & _).
exists pre;exact(conj Past(conj On(conj Cut(conj Same(conj Bank
(payment_active_key bs tx msg fence first pre Keys)))))).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live.
pose proof(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live)as Write.
split;[intro I;exact(Write I owns (or_introl eq_refl) (fun _ _ X=>X))|intro Reader].
destruct Origin as(pre & Past & On & Cut & Same & History).
split;[exists pre;exact(conj Past(conj On(conj Cut(conj Same(proj1(proj1(Heads pre History On Cut)))))))|].
assert(Span:List.In(w2n op)packet_ranges ->
copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true).
{ intro Range;exact(payment_dispatch_ranges start a pre Code (reached_trans _ _ _ _ _ _ At A) Same
(Fuel pre Past On Cut History a op Same A Fetch (or_introl Range))). }
split;intro Byte;assert(Range:List.In(w2n op)packet_ranges)by(unfold packet_ranges;cbn[List.In];intuition congruence).
+ exact(proj1(Span Range)).
+ exact(proj2(Span Range)).
Qed.
End Driver.
End Qz30e8.

Module Qz30e9.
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
Import Qz2752 Qz2753 Qz245d Qz24f4 Qz246c Qz24f2 Qzd62 Qzf0a Qz47e Qzdb Qz3 Qz485 Qz1ac8 Qz1 Qz120d Qz46 Qze5 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz47f Qz10 Qz5 Qzc Qz2cd Qz2d4 Qz479 Qz1ad4 Qz1216.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Import Qze1d Qz170d Qz11fc Qzefc Qz50.
Theorem debit_rollback {F}(s u z:state 64 F) child parent previous k bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(rollback_child_call,u)=(None,z) ->source_work statement_steps rollback_child_call u=Some k ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
forall a,scratchStart<=w2n a ->memory z a=memory s a.
Proof.
intros (_ & (ev & rec & a & b & Fc & _ & _ & (Ev & _) & _ & (floor & Rows) & Links) & _)
Ch Fp Low Gap M Name Active Buf Valid View Call W.
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Mem:memory u=memory s)by exact(f_equal (fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:child_access_rows u floor child a b).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u floor a Mem Dom Byte Ra)(conj(truncate_row_data s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(child_message_links_frame s u child msg Mem Links)as Lu.
destruct(changed_rollback_valid_index u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post & Vz).
split;[exact Post|split;[exact Vz|]].
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Active))as(hp & old & fresh & warm & L).
destruct(changed_rollback_indexed_layout u z child floor a b k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
M Name Fc Ru Lu L Call W)as(_ & _ & Keep).
pose proof(proj1 L)as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
intros addr Hi;rewrite Keep by lia;now rewrite Mem.
Qed.

Theorem history_failed_debit (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf Bank Zero View Run Flow Above.
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(debit_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Roll W)as(Ia & Va & High).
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
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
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

destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c t failed_message_result parent previous r
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC End Flow)as(Len & Pay).
rewrite Pay.
assert(Na:has_word a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return u a _ _ (Var Local(strlit "child")) child _ Fn Name Roll)as(ret & last & Body & ->);exact Name. }
assert(Keep:forall p,frame_record p -> spendable a p=spendable u p).
{ intros p (Lo & Hi & _);change(w2n p+280<=2965299200)in Hi.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(failed_repayment_meter a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite (Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qz30e9.

Module Qz30ea.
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
Import Qzd62 Qzf0a Qzdb Qz1 Qz2bc Qz46 Qze5 Qzd8a Qz324 Qz113c Qz39b Qz11f8 Qz1ad0 Qz11fc Qz17 Qz1ad5 Qz487 Qz47f Qz1ae8 Qz10 Qz1c51 Qz7e Qz843 Qz1c52 Qz5 Qz11f1 Qzc Qz1197 Qz1ad9 Qz1218 Qz1ad4 Qz2050 Qz1216.
Import Qz30e9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_output_range {F}(s u v:state 64 F) child parent previous rec p bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n child+280<=w2n parent ->
owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(None,v) ->
w2n child+280<=w2n previous ->placed_frame_buffer s parent ->
selected_output_range v scratchStart(w2n previous).
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf SO View Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero & _ & Win).
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)
by(left;unfold gas_cell;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=rollback_child_call \/f=incorporate_success_call) ->evaluate(f,u)=(None,z) ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\parent_memory_preserved u z parent).
{ intros f z Case Run.
assert(Post:indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall i,buffer_offset i ->gas_cell z parent i=gas_cell u parent i)).
{ destruct Case as[->| ->].
- destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(debit_rollback s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Run W)as(Iz & Vz & High).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold gas_cell;rewrite Mem;apply High;destruct Off as[->|[->| ->]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Active))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u z child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
M Fr Above Name (proj1 Active) L (Sites _ _ _ _ L) Run)as(top & _ & New & St & Fields & _).
pose proof(conj St (proj2 New))as Iz.
split;[exact Iz|split].
+ left;rewrite Fields by(unfold success_parent_fields;cbn;tauto);unfold gas_cell;rewrite Mem;exact Zero.
+ intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold success_parent_fields;cbn;tauto. }
destruct Post as(Iz & Vz & B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(buffer_fields_transfer u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M) ltac:(destruct Case as[->| ->];cbn;tauto) Run _ (or_introl eq_refl)). }
destruct(message_arm_parent_memory u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm (or_introl eq_refl))as(Fields & Transfer).
assert(Pair:indexed_stack_state v parent previous bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(valid_message_arm p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name (reached_root _ _) Active Valid _ Arm (or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto) Run)as(A & B & _);auto. }
destruct Pair as(((Ev & Cur & Emp & StackP) & Handles) & Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(frame_slot_sound key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(arm_exit_copy_range v parent previous (load_table(memory s)rec 80) (load_table(memory s)rec 72)
(mapped_preserved _ _ _ _ Arm M) Fr Ev _ _ _ _).
- unfold buffer_below_rec,load_table;unfold gas_cell in Fields.
rewrite !Fields by(unfold buffer_offset;auto);rewrite Mem.
destruct Original as(fp & Fp & Lo & Room & End).
destruct Joint as(_ & (e & rr & aa & ak & _ & _ & _ & (Ac & _ & _ & Stack0) & _) & _).
unfold active_child in Ac,Ch;rewrite Ch in Ac;injection Ac as <-.
destruct Stack0 as(base & sp & cap & cursor & top & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _ & Ct & Bound).
rewrite Fp in Fc;injection Fc as <-.
exact(conj Lo(conj Room(N.le_trans _ _ (w2n previous) End ltac:(lia)))).
- unfold has_word;rewrite Words by auto;exact Hsize.
- unfold has_word;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold load_table;unfold gas_cell in Fields;rewrite Fields by(unfold buffer_offset;auto);rewrite Mem;exact Fit.
Qed.
End Qz30ea.

Module Qz30eb.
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
Import Qz275f Qz2753 Qz246c Qz24f2 Qz1f4e Qzd62 Qzdb Qz485 Qz1 Qz120d Qz2be Qz2bc Qze5 Qz1b09 Qz11f8 Qz11fc Qz17 Qz487 Qz1ae8 Qz1af8 Qz1b90 Qz5 Qz2d4 Qz1ad9.
Import Qz2762 Qz2328 Qz488 Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_returned_debit (u v:state 64 HostMemory.HostMemory) child parent previous o tail
bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
((tail=cleanup_result /\gas_cell u parent 216=Word(n2w 0)) \/tail=create_success_tail) ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Seq incorporate_success_call tail,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Cases Cu Pu Logs Fu Site Arm Ok.
destruct(cleanup_step_then incorporate_success_call tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch (proj1 Iu) L (Site _ _ _ _ L) Succ)as(top & _ & New & St & Fields & _).
assert(Ic:indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first)
by exact(conj St (proj2 New)).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(successful_repayment_meter u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
destruct Cases as[(-> & Zero)| ->].
- assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Low Gap Bc Ic ZeroC Tail Ok)as(_ & Same).
now rewrite Same.
- pose proof(creation_result_slots c v parent previous o (mapped_preserved _ _ _ _ Succ Mu)
Fr St Low Gap Bc Tail Ok)as Slots.
unfold spendable,cell_nat in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End Qz30eb.

Module Qz30ec.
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
Import Qz18a0 Qz454 Qz3 Qz2049 Qz2df Qzef8 Qz34d Qz45b Qz17 Qz2ff Qz3c Qz1911 Qz7e Qz50 Qz2e8f Qz3020 Qz13e8 Qz18a4 Qz18a9 Qz5 Qz458 Qz8c Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_catch_word {F}(s t:state 64 F) p:
mapped s ->w2n p<scratchStart ->evaluate(child_catch,s)=(None,t) ->
driver_stack_placed s ->memory t p=memory s p.
Proof.
intros Ms Below Run (ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
exact(proj2(exception_catalog_footprint en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)p Below).
Qed.

Theorem history_child_word {F}(ep t:state 64 F) p lower:
mapped ep ->w2n p<scratchStart ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
(forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
memory z p=memory en p /\driver_stack_placed z) ->
memory t p=memory ep p.
Proof.
intros M Below Arm Cut Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(eq_trans(f_equal(fun x=>memory x p)Exit)
(eq_trans(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)))(f_equal(fun x=>memory x p)Entry))).
- destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia))as(Keep & Stack).
assert(Sh:driver_stack_placed h)by(change(driver_stack_placed(state_frame h));now rewrite H).
change(memory u p=memory ep p).
exact(eq_trans(f_equal(fun x=>memory x p)End)
(eq_trans(history_catch_word h last p (path_mapped _ _ _ _ M Caught) Below Hand Sh)
(eq_trans(f_equal(fun x=>memory x p)H)(eq_trans Keep(f_equal(fun x=>memory x p)Entry))))).
Qed.
End Qz30ec.

Module Qz30ed.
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
Import Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz21b1 Qz1cc5 Qz1edc Qz1cb9 Qz191e Qz1a85 Qz15e6 Qzd57 Qz50 Qzefa Qz3041 Qz2e71 Qz2ea1 Qz2e88 Qz2ec3 Qz1b90 Qz9fa Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import ListNotations.

Lemma access_mixed_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames byte:
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
(forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(reserved_chain s bs tx msg fence first frames ->high_cache_gap s msg frames) ->
(byte=84 ->reserved_chain s bs tx msg fence first frames) ->
(byte=85 ->exists floor kb address lo,w2n log<=lo /\
(exists inner,floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner /\
(forall q,List.In q inner ->lo<=w2n(table_address q)) /\
write_guard s bs tx msg fence first frames address inner /\
forall ws item,live_cache s ws item ->forall r,List.In r inner ->
forall b len c k,instance_segments item b len ->instance_segments r c k ->
lo<w2n b+len ->segment_apart b len c k)) ->
access_evidence bs pl rows n bo arr tx log builder msg fence first s frames byte.
Proof.
intros Head Before High Read Write.
pose proof Head as(ws & item & Gaps & _ & Cache & _).
right;split;intro Byte.
- split;[exact Head|].
pose proof(High(Read Byte))as GapHigh.
destruct(Read Byte)as(owns & (hp & old & fresh & warm & _ & _ & _ & _ & TF & FM & _) & Above).
intros h w q Witness b len c k (p & r & I & Rel) Seg.
pose proof(proj2(Above p r I b len Rel))as Gap.
pose proof(cache_transfer (state_frame s) s h w q eq_refl eq_refl eq_refl Witness)as W.
destruct W as(K & (_ & Sl) & _ & _ & B & V & Str & T).
pose proof Cache as(top & _ & _ & _ & _ & K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
rewrite K in K';injection K' as <-.
assert(E:q=item).
{ refine(reusable_address_unique s h top q item
(conj B(conj V(conj Str(fresh_contents_reusable _ _ _ _ _ _ T))))
(conj B'(conj V'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ T')))) _).
congruence. }
subst q;destruct(proj2(proj2(Gaps c k Seg)))as[New|Old].
+ exact(GapHigh w item Cache p r I b len Rel c k Seg New).
+ right;lia.
- split;[|exact High].
split;[exact Head|].
destruct(Write Byte)as(floor & kb & address & lo & Low & inner & Rows & Registered & OK & Clear).
exists ws,item,kb;split;[exact Cache|split].
+ exact(Before ws item Cache).
+ exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
pose proof(proj1(proj1 Group r (in_or_app _ _ _ (or_introl I))))as Ready.
pose proof(reusable_segment_above_address s hp r c k Ready S).
pose proof(Registered r I).
destruct(N.le_gt_cases (w2n b+len) lo)as[Below|Above];[left;lia|].
exact(Clear ws item Cache r I b len c k Seg S Above).
Qed.

(* Specialization for a cache that predates the journal allocation. *)



(* The old heap bound here is explicitly before the journal. For later
   transactions use access_mixed_cache with a journal frame instead. *)
End Qz30ed.

Module Qz30ee.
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
Import Qz1cba Qz2061 Qzd62 Qz1718 Qz191e Qz1a85 Qz2016 Qz15e6 Qzd57 Qz191d Qz3041 Qz2e71 Qz2e88 Qz2ea8 Qz30ed Qz2ec4 Qz1b90 Qz1b0a Qzd6c Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import ListNotations.

(* The suspended frames may use different witnesses for the history.
   Replay asks about actual target slots, so each frame can use its own. *)



(* Fix the registry before choosing the inner tables. Unrelated extra
   entries in another admissible history do not need to be protected. *)
Definition registered_gap {F}(s:state 64 F) prior (region:word 64->N->Prop):=
forall hp q,heap_ptr_at s hp ->reusable_instance_ready s hp q ->
registered_storage_table prior(table_address q) ->
apart_from region q.

Definition storage_observed {F}(s:state 64 F) (frames:list(word 64*word 64)) bs tx msg fence first lo b len:=
(reserved_chain s bs tx msg fence first frames /\exists p r,List.In(p,r)frames /\relocated_segment s p b len) \/
(lo<w2n b+len /\exists ws item,live_cache s ws item /\instance_segments item b len).

Lemma gap_rows {F}(s:state 64 F) bs pl rows n bo arr tx log buf address msg fence first lo prior:
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor lo prior ->
exists inner,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner /\
(forall q,List.In q inner ->registered_storage_table prior(table_address q)).
Proof.
intros (rn & all & N & Cap & Dir & T & Rt & O & Ext & Cv) Floor.
destruct(registry_subset prior all)as(L & Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+ intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
split.
* refine(group_sub s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
* intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+ intros p R;destruct(Cv p R)as(q & J & Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;exact(proj2(proj1(Spec r)J)).
Qed.

Theorem access_registered {F}(s:state 64 F) (frames:list(word 64*word 64)) bs pl rows n bo arr tx log buf msg fence first byte:
receipt_cache_owner s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(reserved_chain s bs tx msg fence first frames ->high_cache_gap s msg frames) ->
(byte=84 ->reserved_chain s bs tx msg fence first frames) ->
(byte=85 ->exists address lo prior,w2n log<=lo /\
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\pointer_floor lo prior /\
registered_gap s prior (storage_observed s frames bs tx msg fence first lo)) ->
access_evidence bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s frames byte.
Proof.
intros Owner Loc High Read Write.
refine(access_mixed_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owner Loc High Read _).
intro Byte;destruct(Write Byte)as(address & lo & prior & Low & Live & Floor & Gap).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner & Rows & Reg).
exists first,(n2w 0),address,lo;split;[exact Low|].
exists inner;split;[exact Rows|split;[intros q I;exact(Floor _ (Reg q I))|]].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
assert(Clear:forall q,List.In q inner ->apart_from(storage_observed s frames bs tx msg fence first lo)q).
{ intros q I;exact(Gap hp q (proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)). }
split.
- intro R.
intros p r I base len Rel q Hit b k c m (-> & ->) Seg.
apply(Clear q Hit base len c m);[left;split;[exact R|exists p,r;auto]|exact Seg].
- intros ws item Cache r I b len c k Seg S Above.
apply(Clear r I b len c k);[right;split;[exact Above|exists ws,item;auto]|exact S].
Qed.

Lemma registered_parked {F}(s:state 64 F) (frames:list(word 64*word 64)) bs pl rows n bo arr tx log buf address msg fence first lo prior:
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor lo prior ->
reserved_chain s bs tx msg fence first frames ->
registered_gap s prior (storage_observed s frames bs tx msg fence first lo) ->
parked_journal s frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Live Floor R Gap.
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner & Rows & Reg).
refine(rows_parked s frames bs pl rows n bo arr tx log buf address msg fence first lo inner Rows _).
destruct Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
intros q I b len c k Rel Seg.
exact(Gap hp q (proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)
b len c k (or_introl(conj R Rel)) Seg).
Qed.
End Qz30ee.

Module Qz30ef.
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
Import Qz1cba Qz20fd Qz1a59 Qzd62 Qzdb Qz191e Qz1c6 Qz2e3 Qzd57 Qzf43 Qzf Qz191d Qz1c30 Qz50 Qz51 Qz3041 Qz2e71 Qz2e88 Qz30c3 Qz30ee Qz1b90 Qz1b0a Qzd78 Qzd6c Qz67b Qz9fd Qz162.
Import Qz2e8e.
Import Qz1f52.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Section StorageHead.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).

(* Observe both the deletion table and the heap-backed log vector.
   The existing consumers for deletion-only writes use the left injection. *)
Definition packet_observed (s:state 64 F) frames lo b len:=
(reserved_chain s bs tx msg fence first frames /\exists p r,List.In(p,r)frames /\packet_allocations s p b len) \/
(lo<w2n b+len /\exists ws item,live_cache s ws item /\instance_segments item b len).

Definition packet_cache_gap (s:state 64 F) (frames:list(word 64*word 64)):=
forall ws item,live_cache s ws item ->forall p r,List.In(p,r)frames ->
forall base len,packet_allocations s p base len ->
forall d size,instance_segments item d size ->w2n msg+176<=w2n d ->segment_apart base len d size.

Definition storage_head (s:state 64 F) frames :=
receipt_cache_owner s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
(forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(reserved_chain s bs tx msg fence first frames ->packet_cache_gap s frames) /\
exists address lo prior,w2n tx<=lo /\
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\pointer_floor lo prior /\
registered_gap s prior (packet_observed s frames lo).

Lemma storage_head_eq x y frames:
state_frame y=state_frame x ->storage_head x frames ->storage_head y frames.
Proof.
intros E ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & State & Floor & Gap).
assert(Mem:memory y=memory x)by exact(f_equal (@memory _ _) E).
assert(Gl:globals y=globals x)by exact(f_equal (@globals _ _) E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal (@memaddrs _ _) E).
assert(B:be y=be x)by exact(f_equal (@be _ _) E).
assert(MG:memory_globals y=memory_globals x)by(unfold memory_globals;now rewrite Mem,Gl).
pose proof(fun w q H=>live_cache_same y x w q H (eq_sym MG)(eq_sym Dom)(eq_sym B))as Back.
pose proof(reserved_chain_mg y x bs tx msg fence first frames (eq_sym Mem)(eq_sym Gl)(eq_sym Dom)(eq_sym B))as R.
assert(Rel:forall p b len,packet_allocations y p b len ->packet_allocations x p b len).
{ unfold packet_allocations,relocated_segment,gas_cell;now rewrite Mem. }
split.
{ exists ws,item;refine(conj Gaps(conj(cache_placed_eq _ _ _ _ E Place)(conj(live_cache_same _ _ _ _ Cache MG Dom B)_))).
exact(preserve_reservations_frame x y bs tx msg fence first E _ Tables). }
split;[intros w q H;exact(Loc w q (Back w q H))|split].
{ intros C w q H p r I b len L;exact(High(R C) w q (Back w q H) p r I b len (Rel p b len L)). }
exists address,lo,prior;refine((conj Low(conj(rollback_live_p_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E State)(conj Floor _)))).
intros h q H Ready Reg b len c k Watch Seg.
assert(Hs:heap_ptr_at x h)by(unfold heap_ptr_at;rewrite <-(f_equal (@globals _ _) E:globals y=globals x);exact H).
assert(Rs:reusable_instance_ready x h q).
{ destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame y x h h _ _ _ (table_lanes q)_ Contents (N.le_refl _) Width eq_refl);
[symmetry;exact(f_equal (@memaddrs _ _)E)|symmetry;exact(f_equal (@be _ _)E)|intros;now rewrite Mem]. }
apply(Gap h q Hs Rs Reg b len c k);[|exact Seg].
destruct Watch as[(C & p & r & I & L)|(Above & w & it & K & S)].
- left;split;[exact(R C)|exists p,r;exact(conj I(Rel p b len L))].
- right;split;[exact Above|exists w,it;exact(conj(Back w it K)S)].
Qed.

Theorem storage_head_sites:
w2n log<=w2n tx ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->Live x ->live_history Live head x ->forall ev rec tail,current_chain x ev rec tail ->storage_head x ((ev,rec)::tail)) ->
receipt_packet_cases start head lower bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros LogTx Heads;split.
- intros x y j Past On Run Next L H Ly Cut Work Bank Full Stack Owner Order (_ & R) Logs Clean
child rec parent prev rest Chain Fp Above Startup Obs P count N Positive.
assert(Time:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(Heads x Past On Time L H child rec _ Chain)as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
pose proof(R child rec _ Chain)as All.
refine(registered_parked x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor _ _).
+ refine(reserved_chain_sub _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]].
- intros x Past On Time L H Keys Targets a u byte E Visit Fetch Call Low ev rec tail Chain Route.
destruct(storage_head_eq x a _ E (Heads x Past On Time L H ev rec tail Chain))as(Owner & Loc & High & Write).
refine(access_registered a _ bs pl rows n bo arr tx log buf msg fence first byte Owner Loc _ _ _).
+ intros R w i C p r I b len Rel;exact(High R w i C p r I b len(or_introl Rel)).
+ intro Byte;destruct Route as[(_ & R)|(Wrong & _)];[exact R|lia].
+ intros _;destruct Write as(address & lo & prior & BelowPrior & State & Floor & Gap).
exists address,lo,prior;refine(conj (N.le_trans _ _ _ LogTx BelowPrior)(conj State(conj Floor _))).
intros hp q Hp Ready Reg b len c k Watch Seg;apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(Rsv & p & r & I & Rel)|Cache];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]].
Qed.
End StorageHead.
End Qz30ef.

Module Qz30f0.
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
Import Qz1cba Qz20dc Qz21b1 Qzd62 Qzdb Qz1715 Qz16f4 Qz191e Qzd57 Qz260 Qz1aab Qzefa Qz30ef Qz1b90 Qz1b0a Qzd78 Qzdea Qzd6c Qz9fd Qzde9.
Import Qz1f52.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* An existing packet region is covered by the old reservation. A new
   allocation is above both the old cache and the registered rows. *)
Theorem storage_heap_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp stop:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
table_heap_frame s t hp stop ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
w2n hp<=w2n b) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next.
Proof.
intros ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Frame Ws J L C Before After Step.
pose proof Frame as[Ptr Top Al (Mono & Max) Bs Ts Dom Byte Words].
pose proof Cache as(h & H & _ & _ & BaseWs & W).
pose proof(heap_fold s hp h Ptr H)as Same;subst h.
pose proof(cache_regions_fit s hp ws item BaseWs W)as Fit.
assert(Live:live_cache t ws item).
{ exists stop;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(cache_regions_frame s t hp stop ws item W Mono Ws Dom Byte).
intros b len a Seg (_ & End);apply Words;specialize(Fit b len Seg);lia. }
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(owning_heap_frame s t _ _ _ _ _ _ hp stop Tables Frame)))).
destruct Place as(l & u & Min & P).
pose proof P as(tab & b & k & v & c & S & Bound & _).
pose proof W as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as(_ & _ & End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k (or_intror Seg));lia. }
exists address,lo,prior;split;[exact Low|split].
{ exact(rollback_live_p_heap s t hp stop bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first prior R Frame J L C Before After). }
split;[exact Fl|].
intros h r Ht Rt Registered b len c k Alloc Seg.
destruct R as(rn & rows0 & _ & _ & _ & _ & (p & old & fresh & warm & Lay) & _ & Ext & Cover).
pose proof(heap_fold s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq & _).
pose proof Rq as(Base & Width & Wide & Contents).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:reusable_instance_ready t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A (_ & End);apply Words;destruct(Bounds d m A)as(_ & _ & Bound);lia. }
assert(q=r)by exact(reusable_address_unique t stop h q r Ready Rt Eq);subst q.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+ exact(Apart hp r Ptr Rq Registered b len c k (or_introl Old) Seg).
+ right;destruct(Bounds c k Seg)as(_ & _ & Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End Qz30f0.

Module Qz30f1.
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
Import Qzed7 Qz1cb6 Qz24d2 Qz2180 Qz1bea Qz2f5 Qzd57 Qz260 Qz1bd7 Qzed6 Qz7e Qz30ef Qz30f0 Qz1b90 Qz1d.
Import Qzf61 Qz22d8 Qz1d6d Qz2093 Qz2061 Qz22d9 Qz22da Qz1bfe Qz1bf6 Qzdb Qz13d2 Qz13cd Qz1403 Qz13d6 Qz1b19 Qz1bf Qz46 Qz1b09 Qz2e3 Qzd8a Qz17 Qz13a3 Qz90 Qz1b00 Qz1911 Qz1beb Qzef9 Qz2ea2 Qz2ea3 Qz13e8 Qz1b0a Qz5 Qz1fcd Qz190e Qz2cd Qz2db Qz162 Qz1b08 Qz4b.
Import Qz1b10 Qz1b0f Qz1b03 Qz67b Qz1bed.
Import Qz1f52.
Import Qz2ea5 Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

Local Opaque opcode_effect_check stack_effect.

(* Instantiate the packet theorem with membership in the original chain.
   This retains the provenance of the vector as well as the deletion table. *)
Definition chain_regions (s:S) (frames:list(word 64*word 64)) b len:=
exists p r,List.In(p,r)frames /\packet_allocations s p b len.

Lemma chain_regions_seed s ev rec tail:
current_chain s ev rec tail ->packet_segments s (chain_regions s ((ev,rec)::tail)).
Proof.
intros(E & R & Chain) e top rest (E' & R' & Other).
rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(chain_determined s ev rec _ Chain _ Other)as Eq;injection Eq as <-.
intros p r I b len Item;exists p,r;auto.
Qed.

Lemma chain_regions_exit (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
startup_stack t ev rec ->observed_equal s t ev rec ->
current_chain t ev rec tail.
Proof.
intros(_ & _ & Chain) N (E & R & _) Obs.
exact(conj E(conj R(transport_spill_links s t ev rec _ _ Chain
(proj1(nested_link_cells _ _ _ _ _ N)) Obs))).
Qed.

Theorem storage_priced input ctxt s0 k (a out:S) root stack ev rec tail (op:word 8) l bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
current_chain a ev rec tail ->receipt_order a ->
storage_head bs pl rows n bo arr tx log buf msg fence first a ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first out ((ev,rec)::tail).
Proof.
intros D start Site Price Fetch M N Live Call Before After R Chain Ord Old.
pose proof R as(_ & (hp & old & fresh & warm & Hp & Al & Hi & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(packet_priced input ctxt s0 k a out root stack ev rec tail op hp l _ D Site Price Fetch M N Live Hp Hi Chain Call
(conj(chain_regions_seed a ev rec tail Chain) Ord))as(Xu & Obs & Back & _).
pose proof(chain_regions_exit a out ev rec tail root stack Chain N (proj1(proj1 Xu)) Obs)as Cu.
destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Low Gap (proj1 Sx) Hp Hi Call)as(_ & K & W).
pose proof(priced_dispatch_counters a out ev rec op M Fe (proj1 Sx) Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(storage_heap_step a out bs pl rows n bo arr tx log buf msg fence first _ _ hp hp Old _ _
(J Qz260.journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto)) (J (strlit "journal_cap") ltac:(cbn;tauto)) Before After _).
- constructor;[exact Hp|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Call).
- intros _ p r I b len Seg;left;exact(conj R(Back ev rec tail Cu p r I b len Seg)).
Qed.
End Qz30f1.

Module Qz30f2.
Import Qz44e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f46 Qz1b68 Qz1f57 Qzd62 Qz13d2 Qz13d3 Qz13cd Qz13d6 Qz1b19 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz22 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz2ff Qz1c3f Qz1c41 Qz60f Qz10 Qz1911 Qz1bec Qz1c30 Qz1ffd Qz1fed Qz1ecd Qz1b2a Qz1be8 Qz7e Qz50 Qz51 Qz3041 Qz2ea5 Qz30c3 Qz2ecd Qz2ea4 Qz2ea6 Qz2ea3 Qz30ef Qz30f1 Qz463 Qz1a3 Qz5 Qz1fcf Qz1d Qzc Qz2cd.
Import Qz2e8e.
Import Qz30e7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition storage_chains (x:state 64 F) :=
forall ev rec tail,current_chain x ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((ev,rec)::tail).
Definition protected_driver (x:state 64 F) :=
packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x /\
storage_chains x.
End Protected.

(* Frame-local writers preserve the active continuation. A single
   storage postcondition on that chain covers every chain at the next head. *)
Lemma stationary_chains (start x a u y:S) root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
nested_frames root stack ((ev,rec)::tail) ->spill_chain x ev rec ((ev,rec)::tail) ->
launch_chain start x root rec stack ->xinv ev rec tail l u ->observed_equal a u ev rec ->
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:observed_equal x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey & Cy & _).
destruct(preserve_driver_chains start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp & _).
intros e r rest (E' & R' & C').
unfold active_child in Ey;rewrite Ey in E';injection E' as <-;rewrite Cy in R';injection R' as <-.
pose proof(chain_determined y ev rec _ Sp _ C')as Eq;injection Eq as <-.
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.

Theorem protected_priced input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After (Full & Old & Owned & Order & Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l & X) & _).
assert(Ca:current_chain a ev rec tail).
{ pose proof(f_equal (@globals 64 _) Entry:globals a=globals x)as G.
unfold current_chain;rewrite G;exact(conj E(conj Cur(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Entry) Spill))). }
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry) R)as Ra.
pose proof(storage_priced input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first
D Site Price Fetch Ma Nest Xa Call Before After Ra Ca (receipt_order_frame x a Entry Order)
(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx)))as Su.
destruct(packet_owner_frame x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(receipt_order_frame x a Entry Order)as Ord.
pose proof(fun Q=>packet_priced input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step (above_message msg)(conj(packet_stack_frame x a msg Entry Old) Ord))as(Xu & Obs & _).
exact(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs Su).
Qed.

Section Prefix.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition payment_packets (Live:S->Prop):=
forall x,live_history Live head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition storage_transitions (Live:S->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem protected_chains input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_packets start head lower bs tx msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
forall z,live_history Live head z ->enters_loop frame_guard z=true ->lower<=clock z ->
storage_chains bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qz2c4.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full & Stack & Owner & Order).
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first x)
by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous (Ly On) Old)as(Clean & Other).
destruct(classic(cleanup_step(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(priced_stack_at a op))as[Price|Rest].
+ exact(protected_priced input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia) Price Fetch Call Before After Old).
+ exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.

Theorem protected_sites input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_packets start head lower bs tx msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head lower bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(storage_head_sites start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(protected_chains input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D At Before After Seed Packets Steps z History On Time).
Qed.

Theorem placed_storage_initial input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start(cut+1) ->saved_pair_words Qz1d.entry_call start(cut+1) ->
cut<=clock head+1 ->root_structure head ->root_operand_placement head ->beacon_packet_fields head ->
(root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail)) ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(singleton_banked start(initial_frames head)Root
(allocated_root_seed input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(receipt_packet_start head msg Root Seed)|]].
2:{ split;[|exact(conj(receipt_order_start head Root Seed)Head)].
destruct Bank as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
destruct(Head ev rec tail (conj E(conj Cur Spill)))as((ws & item & _ & _ & _ & Tables) & _).
exact(packet_owner_start head bs tx msg fence first _ Root Seed Tables). }
refine(root_full_head start (initial_frames head) Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e & r & tail & root & stack & Exec & _).
pose proof(proj1 Exec)as(A & C & _).
unfold active_child in Ev,A;rewrite Ev in A;injection A as <-;rewrite Cur in C;injection C as <-.
destruct(Seed ev rec Ev Cur)as(l & Packet & Place & Slot & _).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End Qz30f2.

Module Qz30f3.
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
Import alignment.
Import SourceSemantics.
Import extra.
Import Qz1cba Qzd62 Qz1715 Qz1a85 Qzd57 Qzefa Qz2e71 Qz30ee Qz30ef Qz1b90 Qz1b0a Qz680 Qzd6c Qz1a51 Qz67b Qz9fd Qz162 Qz9f7.
Open Scope N_scope.

(* A single nonce entry takes 16 bytes. The cache setter preserves
   separation even for regions smaller than a memory frame packet. *)
Definition cache_separation_step (hp:word 64) item post :=
forall b len,88<=w2n b ->16<=len ->w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
forall c k,instance_segments post c k ->segment_apart b len c k.

Lemma inner_segment_span {F}(s:state 64 F)hp r c k:
reusable_instance_ready s hp r ->instance_segments r c k ->w2n(table_address r)<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(ready_segments_below s hp r c k Row Seg)as B.
destruct Row as(Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity,Qz9fd.table_stride in *;nia.
Qed.
End Qz30f3.

Module Qz30f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qzd6b Qz1eef Qz1cba Qz20dc Qz1924 Qz1a59 Qz1a6b Qz22f7 Qzd62 Qzdb Qz455 Qz2f5 Qz17 Qz2e71 Qz30f3 Qz30ef Qz5 Qz67b Qz9fd Qz9ae Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A segment left by an earlier call can be between the block and the
   current transaction. Compare it to the registry floor, not the message. *)
Theorem storage_head_epilogue {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
mapped x ->w2n bs+80<=w2n log ->88<=w2n log ->
evaluate(epilogue_call,x)=(None,y) ->epilogue_protected x y ->group_pass x y log ->
preserves_reservations x y bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
receipt_cache_owner y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
exists ws item,live_cache x ws item /\live_cache y ws item.
Proof.
intros M Before Low Run (_ & _ & Dom & Mono) Pass Preserve
((ws & item & Gaps & Placed & Live & Rt) & _ & _ & address & lo & prior & Lower & Rx & Floor & Gap).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BT & _).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof Live as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len,(b=early /\len=span) \/cache_regions ws item b len ->
forall a,contained_word b len a ->memory y a=memory x a).
{ intros b len O.
refine(proj1(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _)).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
pose proof(proj1(inner_segment_span x top r c k Ready Seg))as Above.
pose proof(Floor _ Registered)as Bottom.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ left;unfold early,span;change(w2n(n2w 88:word 64))with 88;lia.
+ left;lia.
+ destruct(N.le_gt_cases (w2n b+len) lo)as[Small|Large];[left;lia|].
apply(Gap top r P Ready Registered b len c k);[right;split;[exact Large|exists ws,item;auto]|exact Seg]. }
pose proof(Preserve owns Rt)as Next.
assert(New:live_cache y ws item).
{ pose proof Next as(stop & os & fs & wm & Ptr & Align & Bound & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(cache_regions_frame x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
+ intros b len a S;exact(Replay b len(or_intror S)a). }
split;[|exists ws,item;auto].
exists ws,item;refine(conj Gaps(conj _(conj New Next))).
exists l,u;split;[exact Min|].
apply(cache_bounded_frame x y ws bs l u (table_address item) Forest Id Earlier).
intros a A B;apply(Replay early span(or_introl(conj eq_refl eq_refl))).
unfold contained_word,span,early;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz30f4.

Module Qz30f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import Qz1cba Qz20dc Qz2f5 Qz25f Qz12ff Qz17 Qz1793 Qz50 Qz2e71 Qz2c3 Qz5 Qze5f Qz162.
Import Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma receipt_root_owner {F}(s t last:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->evaluate(root_finish,s)=(None,t) ->state_frame last=state_frame t ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
receipt_cache_owner last bs pl rows n bo arr tx log builder msg fence first /\
preserves_reservations s last bs tx msg fence first /\
exists ws item,live_cache s ws item /\live_cache last ws item.
Proof.
intros M Run E (ws & item & Gap & Placed & Live & Tables).
pose proof(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k table_global_keys \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals 64 F) E:globals last=globals t).
refine(run_keeps_key k(fun _=>false)_ (root_finish,s)(proj1 M) _ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)root_finish=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Dom:memaddrs last=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F) E)D).
assert(Byte:be last=be s)by exact(eq_trans(f_equal (@be 64 F) E)B).
pose proof Live as(h & H & A & Cap & Low & Cache).
assert(Ptr:heap_ptr_at last h)by(unfold heap_ptr_at;rewrite Key by(cbn;tauto);exact H).
assert(New:live_cache last ws item).
{ exists h;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
refine(witness_cache_word_frame s last h h ws item Cache (N.le_refl _) Dom Byte (Key _(or_intror eq_refl)) _).
intros;now rewrite Mem. }
assert(Pass:preserves_reservations s last bs tx msg fence first).
{ intros owns RT.
refine(reserved_tables_across_older_frame s last bs tx msg fence first h h _ RT H Ptr A
(conj(N.le_refl _)Cap) (Key (strlit "bs") ltac:(cbn;tauto)) (Key (strlit "ts") ltac:(cbn;tauto)) Dom Byte _).
intros;now rewrite Mem.
}
split;[|split;[exact Pass|exists ws,item;auto]].
exists ws,item;refine(conj Gap(conj _(conj New _))).
- destruct Placed as(lo & hi & L & Forest).
destruct Cache as(_ & (_ & Slot) & _ & Older & _).
exists lo,hi;split;[exact L|].
refine(cache_bounded_frame s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
- exact(Pass _ Tables).
Qed.
End Qz30f5.

Module Qz30f6.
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
Import Qzd6b Qz18a0 Qz1cba Qz1924 Qz21b1 Qz1a59 Qz1a6b Qz26b5 Qzd62 Qz18f8 Qz1735 Qz1733 Qz1c6 Qz22 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz7e Qz50 Qz2e71 Qz1a7e Qz2e8e Qz30f2 Qz30f4 Qz30ef Qz30f5 Qz2c3 Qz5 Qz1d Qz162 Qz189c.
Import Qz455 Qz1a83.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_epilogue_links {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qz455.epilogue_call,x)=(None,ep) ->
caller_table_links ep /\epilogue_protected x ep /\preserves_reservations x ep bs tx msg fence first.
Proof.
intros M Bounds Links H Run.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(conj(caller_table_links_frame x ep Eq Links)(conj (epilogue_frame x ep Eq) (preserve_reservations_frame x ep _ _ _ _ _ Eq))). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W)as(_ & End & High & Move & _).
split;[exact(caller_table_links_frame last ep Fl End)|].
split.
- exact(epilogue_trans x e ep (epilogue_frame x e Fe)(epilogue_trans e last ep High(epilogue_frame last ep Fl))).
- exact(preserve_reservations_trans x e ep _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Fe)
(preserve_reservations_trans e last ep _ _ _ _ _ Move (preserve_reservations_frame last ep _ _ _ _ _ Fl))).
Qed.
End Qz30f6.

Module Qz30f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1a56 Qz1a5b Qz6b5 Qz18ac Qz13e7 Qzd62 Qz14f1 Qz14f3 Qz1514 Qz6b3 Qzdb Qz3 Qz1 Qzd68 Qz46 Qzd64 Qz1923 Qz17 Qz15c4 Qzd63 Qz18a4 Qz2d83 Qz1a65 Qz18cb Qz1553 Qzd6c Qz67b Qz9fd Qzd65 Qz6b0 Qz162 Qz9f7 Qzd66 Qz889 Qze1d Qz18e9.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
(* A restore uses a key in the destination table itself. Keeping the
   directory must therefore use the resident insertion rule. *)
Theorem history_resident_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\truncate_row t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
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
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(resident_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(linked_insert_preserves_directory_resident s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & _ & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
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

Lemma history_tx_undo {F}(en fin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) (owns:word 64->N->Prop) tab key rv:
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped en ->registered_heap en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) ->
undo_key en tab key ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists old,has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
registered_heap fin bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Proof.
intros Cover M Init (off & I & Slot) Undo T K [Delete|(old & V & Put)];
destruct(journal_mutable_spec off I)as(spec & Tin & Mut & Eq);rewrite <-Eq in Slot.
- destruct(registered_mutable_delete en fin bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns spec tab rv
(fun b len B=>Cover b len(or_introl B)) (proj1 Init)(proj2 Init) Tin Mut Slot M T Delete)
as(G & C & _);[|exact(conj G C)].
intros _ hp row H ((_ & Field) & _) Ready.
exact(proj2(proj1(undo_key_at en tab key hp row Undo H ltac:(congruence) Ready))).
- exact(proj1(proj2(history_resident_set false en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key old rv owns
Cover M Init Tin Mut (resident_from_undo en tab key Undo) Slot T K V Put))).
Qed.
End Qz30f7.

Module Qz30f8.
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
Import Qzd6b Qz18a0 Qz1924 Qz1a6b Qz1a56 Qz1a5b Qzd62 Qzdb Qz1 Qz1715 Qz191e Qzdd7 Qz260 Qz11fa Qz17 Qz191d Qz50 Qz1a6c Qz1a74 Qz1a75 Qz1a76 Qz1a7a Qz161d Qzf0b Qz5 Qz9fd Qz162 Qz189c.
Import Qz3 Qze51 Qz15f0 Qzdeb Qzdee Qz67b Qz2a5 Qz657.
Import Qz1a59 Qz1a5c Qz1a7b Qzd57.
Import Qz1a7c Qz30f7 Qz18a4 Qz18a9 Qzd68 Qzde9 Qz15e6 Qz1757.
Import Qz6b0.
Import Qz1920.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet).
Let Cat:=fun x:state 64 F=>runtime_registered_packet x bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet).

Definition history_inner_undo (w:state 64 F) prior :=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key (ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->inner_extended en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first items ->
List.In r items ->table_address r=tab ->undo_key en tab key ->
mapped en ->Reg en ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Cat fin.

Theorem history_journal_packet (w u:state 64 F)address prior wv:
let builder:=BuilderKeyBuffer buf in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped w ->caller_table_links w ->Reg w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->history_inner_undo w prior ->Reg u.
Proof.
intros builder Cover Room Mw Links Init LiveW Guard Nz B Inner.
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
assert(ExtEn:inner_extended en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top & Alt & Max & _).
assert(Eq:top=h)by(unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm (runtime_lookup_layout_frame en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al (conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G & Ne).
exact(conj(group_data w en _ _ _ Mem Dom Byte G)Ne). }
assert(RegEn:Reg en).
{ refine(registered_table_heap_frame w en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ h h
Mw Init (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room _ _ _).
- constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem].
- rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
apply(registered_message_frame fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FrU).
destruct Target as(h0 & row & Hp & Addr & Row & Zone & Which).
assert(Undo:undo_key en tab key)by(exists h0,row;auto).
assert(Write:evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(_ & Ev)|(_ & Ev & Value)];[now left|right;split;[|exact Ev]].
unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
destruct Which as[Slot|(Registered & _)].
- refine(history_tx_undo en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns tab key rv
Cover Men RegEn Slot Undo T K _).
destruct Write as[Del|Put];[now left|right;now exists old].
- destruct(Cv tab Registered)as(r & Ir & E).
split.
+ pose proof(payment_journal_iteration w u bs pl rows n bo arr tx log buf address msg fence first prior wv)as Move.
exact(preserve_reservations_frame u fin bs tx msg fence first (eq_sym FrU) owns
(proj1(proj2(Move Mw Links LiveW Guard Nz B)) owns (proj1 Init))).
+ exact(Inner count en fin tab key old rv Lw r Count FrEn Registered ExtEn Ir E Undo Men RegEn T K Write).
Qed.

Import Qz1a7e Qz1733 Qz1735 Qz18f8 Qz465 Qz1684.
Theorem history_journal_packets (en last:state 64 F) address prior:
let builder:=BuilderKeyBuffer buf in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->Reg en ->
(forall w,witer journal_guard journal_body en w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
history_inner_undo w prior) ->
Reg last.
Proof.
intros builder Cover Room M Links Bounds (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W Init Inner.
pose proof Bounds as(Before & After & Bo & Arr & _).
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & RegBounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(RegBounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact Init.
- assert(Live0:rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ exists rn,prior,L;exact(conj N(conj Cap(conj Dir(conj Hist(conj Rt(conj O(conj Ext Cv))))))). }
destruct(payment_restore_iterations en w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live0 Wi)as(Mw & Lw & _).
pose proof(restore_head_live_p en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
exact(history_journal_packet w u address prior wv Cover Room Mw Lw IH Live Guard Nz B (Inner w Wi Live)).
Qed.

Import Qz455 Qz30ef Qz18a0.
Definition history_inner_replays (a ep:state 64 F) :=
forall e last,
state_frame e=state_frame a ->state_frame ep=state_frame last ->
witer journal_guard journal_body e last ->
exists address prior,
rollback_live_p e bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
forall w,witer journal_guard journal_body e w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
history_inner_undo w prior.

Theorem history_epilogue_packet (a ep:state 64 F) frames:
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
history_inner_replays a ep ->Reg a ->Reg ep.
Proof.
intros Cover Room Ma Links Bounds Head Epi Replay Init.
destruct(epilogue_exit a ep (proj1 Ma) Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(registered_message_frame a ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq Init). }
destruct(Replay e last Fe Fl W)as(address & prior & Live & Steps).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
apply(registered_message_frame last ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl).
exact(history_journal_packets e last address prior Cover Room Me (caller_table_links_frame a e Fe Links) Bounds
Live W (registered_message_frame a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Init) Steps).
Qed.
End Journal.
End Qz30f8.

Module Qz30f9.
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
Import Qz14be Qzd6b Qz2640 Qz1a5b Qz13e7 Qzd62 Qz14e8 Qz14d5 Qz3 Qz2a5 Qz1 Qz14e7 Qz1715 Qz191e Qz1757 Qz15e6 Qz260 Qz17 Qz15c4 Qz1e49 Qz50 Qz30f8 Qz1a75 Qz1a76 Qz15ba Qz18a4 Qzdeb Qzefd Qz1684 Qzf0b Qz5 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz14f3 Qz1550 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* An inner table is a peer of all block and transaction rows. Only the
   builder index and the directory are outside the peer frame. *)
(* The catalog may overapproximate the set of records. Choose a bounded
   witness together with the packet, never demand a bound for all witnesses. *)
Definition history_bounded_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling :=
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\
catalog_reads_before s hp dir parts records zones ceiling).

Theorem history_peer_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes ceiling:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
mapped s ->runtime_tables_owning s bs tx msg fence first base ->
history_bounded_catalog s bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
payment_peer_words s t bs tx base ->
(forall hp parts records zones index,heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s hp index ->
catalog_directory s hp dir parts records zones ->
catalog_reads_before s hp dir parts records zones ceiling ->
forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros base M (h & os & fs & ws & Lay) Cat Dom Byte Accounts Index Peer Keep.
refine(transport_packet_catalog_fields s t bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Cat Dom Byte Index _).
intros hp parts records zones old fresh index Hp Name Ready Sep Away Block Dir Regions Tx Rows Safe (Protected & Reads).
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & _ & Group & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Ob:old=os).
{ apply(bound_reusable_rows_unique s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(bound_reusable_rows_unique s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(Peer hp old fresh Hp Block Tx
(reusable_rows_by_membership s hp base _ _ (fun r I=>in_or_app _ _ _ (or_introl I)) Group))as(top & Pt & Grow & Words).
specialize(Keep hp parts records zones index Hp Name Ready Dir Reads).
exists top,parts,records,zones;split;[exact Grow|split;[apply directory_growth_refl|split]].
- refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow (or_introl eq_refl) Accounts _).
intros b len Seg;exact(Keep b len (or_introl Seg)).
- split;[|exact Protected].
intros b len x [(-> & ->)|[(-> & ->)|(r & [->|I] & Seg)]] Within.
+ apply(Words bs 80 x);[left;unfold base;left;left;left;auto|exact Within].
+ apply(Words tx 72 x);[left;unfold base;left;right;auto|exact Within].
+ exact(Keep b len (or_intror Seg)x Within).
+ exact(Words b len x (or_intror(ex_intro _ r(conj I Seg))) Within).
Qed.

Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet).

Definition history_inner_bounds (w:state 64 F) prior :=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key (ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->inner_extended en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first items ->
List.In r items ->table_address r=tab ->undo_key en tab key ->
mapped en ->Reg en ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
history_bounded_catalog en bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) (w2n tab).

Theorem history_inner_from_bounds w prior:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
history_inner_bounds w prior ->
history_inner_undo bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w prior.
Proof.
intros Cover BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run.
pose proof(BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run)as Bounded.
pose proof(runtime_subset en bs tx msg fence first _ owns (proj1 Init) Cover)as R.
pose proof R as(h & os & fs & ws & Lay).
pose proof Lay as(H & Al & Lim & _).
destruct(inner_extended_sep en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first items r Ext I h os fs ws Lay)as(Ready & _).
assert(Arg:has_word en(strlit "t")(table_address r))by(now rewrite Addr).
assert(Names:forall k,k=strlit "bal_accounts" \/k=builder_index_name false ->
FLOOKUP(globals fin)k=FLOOKUP(globals en)k).
{ intros k Cases;destruct Run as[Del|(_ & Put)].
- exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) en fin _ (proj1 M) Del).
- exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) en fin _ (proj1 M) Put). }
assert(Inv:memaddrs fin=memaddrs en /\be fin=be en).
{ destruct Run as[Ev|(_ & Ev)];destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _);auto. }
refine(history_peer_catalog en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ _ M R Bounded
(proj1 Inv)(proj2 Inv)(Names _ (or_introl eq_refl))(Names _ (or_intror eq_refl)) _ _).
- destruct Run as[Del|(V & Put)].
+ refine(payment_peer_write en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M (or_intror eq_refl) _ Del).
exists items,r;split;[exact Ext|split;[exact I|split;[exact Arg|intro Bad;discriminate Bad]]].
+ refine(payment_peer_write en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M (or_introl eq_refl) _ Put).
exists items,r;exact(conj Ext(conj I(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
- intros hp parts records zones index Hp Name Live Dir (Pieces & Index) b len Part x Cell.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Gap:apart_from (fun d k=>directory_read_piece en hp dir parts records zones d k \/instance_segments index d k) r).
{ intros d k c size P Target;left.
pose proof(reusable_table_start en hp r c size Ready Target)as Start.
rewrite Addr in Start;apply N.le_trans with (w2n tab);[|exact Start].
destruct P as[D|J];[exact(Pieces d k D)|exact(Index index Name Live d k J)]. }
destruct Run as[Del|(V & Put)].
+ apply(runtime_delete_writes en fin r hp rv Ready (proj1 M) Arg Del).
intros(c & size & Target & Within).
pose proof(Gap b len c size Part Target);unfold segment_apart in *;unfold contained_word in *;lia.
+ assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Part as[Piece|Seg];[exact(directory_piece_bounds en hp dir parts records zones Dir b len Piece)|].
destruct Live as(L & W & Wide & Content);exact(table_contents_segments _ _ _ _ _ _ Content L Wide b len Seg). }
destruct Fit as(Low & Width & Bound).
exact(reusable_set_segment en fin hp r key old rv Ready Hp Lim M Arg K V Put b len x Low Width Bound
(proj1(apart_as_segments _ r)Gap b len Part) Cell).
Qed.
Definition history_replay_separation (a ep:state 64 F) :=
forall e last,
state_frame e=state_frame a ->state_frame ep=state_frame last ->
witer journal_guard journal_body e last ->
exists address prior,
rollback_live_p e bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
forall w,witer journal_guard journal_body e w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
history_inner_bounds w prior.

Lemma history_replays_from_separation a ep:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
history_replay_separation a ep ->
history_inner_replays bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Cover Sep e last Start End Run.
destruct(Sep e last Start End Run)as(address & prior & Seed & Steps).
exists address,prior;split;[exact Seed|intros w Prefix Live].
exact(history_inner_from_bounds w prior Cover (Steps w Prefix Live)).
Qed.
End Journal.
End Qz30f9.

Module Qz30fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1924 Qz1a7d Qz1a56 Qzdb Qz3 Qz191e Qzdd7 Qz191d Qz18b3 Qz189c.
Open Scope N_scope.
Import alignment.

Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
pointer_floor (w2n tx) prior ->caller_table_links x ->w2n b+len<=w2n tx ->
journal_group x log b len.
Proof.
intros Live Floor Links End.
pose proof Live as(count & inner & Name & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist & Rt & _).
pose proof Rt as(top & os & fs & ws & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
assert(Above:forall i tab,w2n i<w2n count ->gas_cell x(journal_slot log i)0=Word tab ->w2n tx<=w2n tab).
{ intros i tab Lt T.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
assert(Field:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word tab ->w2n tx<=w2n tab).
{ intros off I E;destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
pose proof(proj1(Links bs tx Bs Ts)spec tab Tin E);lia. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- apply(Field off);[cbn in Io|-*;tauto|exact S].
- apply(Field 32);[cbn;auto|congruence].
- exact(Floor tab Reg). }
assert(Base:journal_group x log bs 80).
{ refine(group_from_live x bs pl rows n bo arr tx log address builder msg fence first (w2n tx)
(message_table_regions bs pl rows n bo arr tx log builder fence first) bs 80
(ex_intro _ prior(conj Live Floor)) Rt _ _).
- left;left;left;auto.
- intros rn i h r N Lt T H Ready No c k Seg.
rewrite Name in N;injection N as <-;left.
pose proof(Above i _ Lt T);pose proof(reusable_table_start x h r c k Ready Seg);lia. }
destruct Base as(hp & allrows & rn & H & Al & Lim & N & Gr & _ & Targets & _).
rewrite Name in N;injection N as <-.
set(P:=fun tab=>exists i,w2n i<w2n count /\gas_cell x(journal_slot log i)0=Word tab).
destruct(select_journal_rows P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj Name(conj _ (conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & i & Lt & T).
destruct(proj1 Gr r J)as(R & Apart);split;[exact R|].
intros d l c k [[-> ->]|Log] Seg.
* left;pose proof(Above i _ Lt T);pose proof(reusable_table_start x hp r c k R Seg);lia.
* exact(Apart d l c k (or_intror Log) Seg).
+ intros r q Ir Iq;exact(proj2 Gr r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split;[intros i tab Lt T;apply Cover;[exists i;auto|exact(Targets i tab Lt T)]|intros t Bad;contradiction].
Qed.
End Qz30fa.

Module Qz30fb.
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
Import Qz18a0 Qz13e7 Qzd62 Qz2a5 Qz18f8 Qz14e7 Qz191e Qz1757 Qz260 Qz17 Qz191d Qz50 Qz2b72 Qz30f9 Qz30fa Qz1a7e Qz1684 Qz5 Qz162 Qz9f7 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Replay.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,history_frozen s dir (w2n tx) parts records zones index.

Lemma frozen_journal_prefix e w address prior:
mapped e ->caller_table_links e ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p e bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->Frozen e ->witer journal_guard journal_body e w ->Frozen w.
Proof.
intros M Links Bounds Live Floor (parts & records & zones & index & Seed) W.
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & (_ & _ & Dom & Mono) & _ & Pass).
assert(Keys:forall k,k=strlit "bal_accounts" \/k=builder_index_name false ->
FLOOKUP(globals w)k=FLOOKUP(globals e)k).
{ clear Pass Dom Mono;intros k Cases;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
pose proof(payment_restore_iterations e x bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) Path)as(Mx & _).
transitivity(FLOOKUP(globals x)k);[|exact IH].
exact(full_globals_sound k _ (preserves_key_sound k 10)journal_body
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) (dec_clock x) u _ (proj1 Mx) B). }
assert(Byte:be w=be e).
{ clear Pass Dom Mono Keys;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B)))) IH). }
pose proof Seed as(hp & Dir & (Pieces & Idx) & Name & Ready).
pose proof(proj1 Dir)as H.
pose proof Live as(_ & _ & _ & _ & _ & _ & (p & _ & _ & _ & Ptr & _ & Limit & _) & _).
assert(E:p=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst p.
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Limit))))as(top & Pt & Grow & _).
exists parts,records,zones,index.
refine(history_frozen_step e w dir _ _ _ _ _ hp top Seed M H Pt Grow Dom Byte
(Keys _ (or_introl eq_refl))(Keys _ (or_intror eq_refl)) _).
intros b len Part.
assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n b+len<=w2n tx).
{ destruct Part as[P|S].
- destruct(directory_piece_bounds _ _ _ _ _ _ Dir b len P)as(L & Size & End).
exact(conj L(conj Size(conj End(Pieces b len P)))).
- destruct Ready as(L & Width & Wide & Content).
destruct(table_contents_segments _ _ _ _ _ _ Content L Wide b len S)as(U & Size & End).
exact(conj U(conj Size(conj End(Idx index Name (conj L(conj Width(conj Wide Content))) b len S)))). }
destruct Fit as(L & Size & End & Before).
refine(proj2(Pass b len (fun _=>False)L Size _
(journal_before_transaction e bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len Live Floor Links Before))).
intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;exact End.
Qed.

Lemma frozen_same (a e:state 64 F):
mapped a ->Frozen a ->memory e=memory a ->memaddrs e=memaddrs a ->be e=be a ->
FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") ->
FLOOKUP(globals e)(strlit "bal_accounts")=FLOOKUP(globals a)(strlit "bal_accounts") ->
FLOOKUP(globals e)(builder_index_name false)=FLOOKUP(globals a)(builder_index_name false) ->
Frozen e.
Proof.
intros M (parts & records & zones & index & Seed) Mem Dom Byte Ptr Ac Key.
pose proof Seed as(hp & (H & _) & _).
assert(He:heap_ptr_at e hp)by(unfold heap_ptr_at;now rewrite Ptr).
exists parts,records,zones,index.
refine(history_frozen_step a e dir _ _ _ _ _ hp hp Seed M H He (N.le_refl _) Dom Byte Ac Key _).
intros;now rewrite Mem.
Qed.

Theorem frozen_replay_separation (a ep:state 64 F) address:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
runtime_registered_packet a bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) ->
history_read_limit a dir (w2n tx) ->
history_replay_separation bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Ma Links Bounds (prior & State & TxFloor) Packet Limit e last Fe Fl Loop.
assert(Start:Frozen a).
{ destruct Packet as(hp & p & r & z & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
destruct Limit as(top & parts & records & zones & Dir & Reads).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(M:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(rollback_live_p_frame a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe State)as Live.
assert(Seed:Frozen e).
{ refine(frozen_same a e Ma Start (f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe) _ _ _);
rewrite (f_equal(@globals _ _)Fe:globals e=globals a);reflexivity. }
exists address,prior;split;[exact Live|].
intros w Path AtW count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo Men Init T K Run.
pose proof(caller_table_links_frame a e Fe Links)as L.
pose proof(frozen_journal_prefix e w address prior M L Bounds Live TxFloor Seed Path)as At.
pose proof(proj1(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor
M L Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) Path))as Mw.
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)Frame).
assert(En:Frozen en).
{ refine(frozen_same w en Mw At (f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame) _ _ _);
rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct En as(parts & records & zones & index & Found).
exact(history_catalog_meet en bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) (w2n tx) (w2n tab)
(proj2 Init) (history_frozen_limit en dir _ _ _ _ _ Found) (TxFloor tab Registered)).
Qed.
End Replay.
End Qz30fb.

Module Qz30fc.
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
Import Qz14be Qzd6b Qz2640 Qz1a5b Qz13e7 Qzd62 Qz14e8 Qz14d5 Qz3 Qz2a5 Qz1 Qz14e7 Qz1715 Qz191e Qz1757 Qz15e6 Qz260 Qz17 Qz15c4 Qz1e49 Qz50 Qz30f8 Qz1a75 Qz1a76 Qz15ba Qz18a4 Qzdeb Qzefd Qz1684 Qzf0b Qz5 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz14f3 Qz1550 Qz18b3.
Import Qz2b72 Qzc2d Qz14e9 Qz2e76 Qz19a2 Qzd6c Qz1441 Qz18f8 Qz9ec Qz4b.
Import Qz154f Qz21c2 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Give the existing reservation calculus one region containing the actual
   reads. A directory can have additional records, so select its witness
   before adding the region to the live table group. *)
Section Reserve.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Lemma history_reservation_seed:
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
history_read_limit s dir (w2n tx) ->message_warm_order s msg ->w2n arr+128<=floor ->
exists hp parts records zones index,
let read:=fun b len=>directory_read_piece s hp dir parts records zones b len \/instance_segments index b len in
heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
history_frozen s dir (w2n tx) parts records zones index /\
runtime_tables_owning s bs tx msg fence first (fun b len=>owns b len \/read b len) /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.
Proof.
intros (Rt & Reg) Limit (Aa & Ak) Low.
destruct(history_catalog_meet s bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _
Reg Limit (N.le_refl _))
as(hp & parts & records & zones & old & fresh & index & Hp & Dir & Block & Tx & Rows & _ & Safe &
Name & _ & Start & Ready & Apart & _ & _ & Floor & _ & _ & (_ & Reads) & _).
destruct Rt as(h & os & fs & ws & H & Al & Max & BT & TF & FM & MF & FH & B & T & Bo & To & Warm & Group & ND & Bounds).
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H).
subst h.
assert(Ob:old=os).
{ apply(bound_reusable_rows_unique s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(bound_reusable_rows_unique s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
set(read:=fun b len=>directory_read_piece s hp dir parts records zones b len \/instance_segments index b len).
pose proof Dir as(_ & _ & _ & _ & _ & Lists).
assert(Span:forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx).
{ intros b len [P|I];split.
- exact(N.le_trans _ _ _ Low (catalog_read_piece_floor s hp dir _ _ _ floor Lists Floor b len P)).
- exact(proj1 Reads b len P).
- pose proof(instance_span s hp index b len Ready I);lia.
- exact(proj2 Reads index Name Ready b len I). }
exists hp,parts,records,zones,index.
refine(conj Hp(conj Max(conj (ex_intro _ hp (conj Dir(conj Reads(conj Name Ready))))(conj _ Span)))).
exists hp,old,fresh,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k [Owner|Piece] Seg;[exact(Away b len c k Owner Seg)|].
apply in_app_or in I as[Peer|Hot].
+ destruct Piece as[P|Idx].
* destruct(Safe r Peer c k Seg)as(Cover & Records & Zones).
exact(catalog_pieces_apart s hp dir parts records zones c k Lists Cover Records Zones b len P).
* destruct(Apart c k b len (or_intror(or_intror(ex_intro _ r(conj Peer Seg)))) Idx);unfold segment_apart;auto.
+ pose proof(warm_header_after_message s msg ws Warm Aa Ak r Hot).
pose proof(reusable_table_start s hp r c k R Seg).
pose proof(Span b len Piece);left;lia.
- intros b len [Owner|[P|I]].
+ exact(Bounds b len Owner).
+ exact(directory_piece_bounds s hp dir parts records zones Dir b len P).
+ destruct Ready as(Base & _ & Wide & Table);exact(table_contents_segments _ _ _ _ _ _ Table Base Wide b len I).
Qed.
End Reserve.

Section Carried.
Context {F:Type}(bs arr tx log msg fence first dir:word 64).
Definition reserved_history_reads (x:state 64 F):=
exists hp parts records zones index,
let read:=fun b len=>directory_read_piece x hp dir parts records zones b len \/instance_segments index b len in
heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir (w2n tx) parts records zones index /\
runtime_tables_owning x bs tx msg fence first read /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.




(* Older reservations survive even when a setter relocates its own arrays.
   Narrow the next witness to the pieces still read through that directory. *)


End Carried.
End Qz30fc.

Module Qz30fd.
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
Import Qz14be Qzd6b Qz2640 Qz1a5b Qz13e7 Qzd62 Qz14e8 Qz14d5 Qz3 Qz2a5 Qz1 Qz14e7 Qz1715 Qz191e Qz1757 Qz15e6 Qz260 Qz17 Qz15c4 Qz1e49 Qz50 Qz30f8 Qz1a75 Qz1a76 Qz15ba Qz18a4 Qzdeb Qzefd Qz1684 Qzf0b Qz5 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz14f3 Qz1550 Qz18b3.
Import Qz2b72 Qzc2d Qz14e9 Qz2e76 Qz19a2 Qzd6c Qz1441 Qz18f8 Qz9ec Qz4b.
Import Qz154f Qz21c2 Qzd57.
Import Qzefa Qz1444 Qz14e3 Qz30fc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The driver carries a fixed reservation predicate. Intersect the live
   witness with each writer's witness to drop any unused account records
   that the writer did not promise to preserve. *)
Section Fixed.
Context {F:Type}(dir:word 64)(lo ceiling:N)(owns:word 64->N->Prop).
Definition covered_reads (s:state 64 F):=
exists hp parts records zones index,heap_ptr_at s hp /\
history_frozen s dir ceiling parts records zones index /\
forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
owns b len /\lo<=w2n b /\w2n b+len<=ceiling.

Lemma covered_limit s:covered_reads s ->history_read_limit s dir ceiling.
Proof.
intros(hp & parts & records & zones & index & H & Seed & _).
exact(history_frozen_limit s dir ceiling parts records zones index Seed).
Qed.

Lemma covered_same s t:state_frame t=state_frame s ->covered_reads s ->covered_reads t.
Proof.
intros E (hp & parts & records & zones & index & H & (h & Dir & Reads & Name & Ready) & Sub).
exists hp,parts,records,zones,index.
split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|split].
- exists h;split;[exact(catalog_directory_same_frame s t h dir parts records zones E Dir)|].
change(catalog_reads_before(state_frame t)h dir parts records zones ceiling /\
FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address index)) /\
instance_ready(state_frame t)h index).
rewrite E;auto.
- intros b len P;apply Sub.
change(directory_read_piece(state_frame s)hp dir parts records zones b len \/instance_segments index b len).
now rewrite <-E.
Qed.

Lemma covered_step (s t:state 64 F) hp top parts records zones index:
covered_reads s ->
history_frozen s dir ceiling parts records zones index ->mapped s ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
covered_reads t.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(n & Dir & Reads & Name & Ready) M H P Grow Dom Byte A I Keep.
assert(U:forall u,heap_ptr_at s u ->u=hp)by(intros u Hu;unfold heap_ptr_at in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m (proj1 Old))as ->;pose proof(U n (proj1 Dir))as ->.
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(history_directory_meet s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,directory_read_piece s hp dir ps common zs b len ->
directory_read_piece s hp dir ps rs zs b len /\directory_read_piece s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(directory_read_piece_origin s s hp hp dir parts ps records zones Dir (fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:history_frozen s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
assert(W:forall b len,directory_read_piece s hp dir ps common zs b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Q;exact(Keep b len(or_introl(proj2(Back b len Q)))). }
exists top,ps,common,zs,index;split;[exact P|split].
- refine(history_frozen_step s t dir ceiling ps common zs index hp top Seen M H P Grow Dom Byte A I _).
intros b len [Q|Q];[exact(W b len Q)|exact(Keep b len(or_intror Q))].
- intros b len [Q|Q];apply Span;[left|now right].
exact(proj1(Back b len(directory_read_piece_origin s t hp top dir ps ps common zs Both W b len Q))).
Qed.
End Fixed.

Lemma covered_reserved {F}(s:state 64 F)bs arr tx msg fence first dir owns:
runtime_tables_owning s bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns s ->
reserved_history_reads bs arr tx msg fence first dir s.
Proof.
intros R (hp & parts & records & zones & index & H & Frozen & Span).
pose proof R as(h & _ & _ & _ & Ptr & _ & Max & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen(conj (runtime_subset s bs tx msg fence first _ _ R _) _)))).
- intros b len I;exact(proj1(Span b len I)).
- intros b len I;exact(proj2(Span b len I)).
Qed.
End Qz30fd.

Module Qz30fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz46 Qz6d7 Qz1f5c Qz18c6 Qzf0b Qz46c Qz2a3 Qz2f5 Qzdc8 Qz60f Qz9df Qzdc9 Qzdb Qz2c9 Qz7e Qz19d Qz1d Qz51 Qz17 Qz5 Qz3 Qz2ff Qz4b9 Qz196 Qz162 Qz4c Qz4b Qz22 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1fe2 Qz9e0 Qz38f Qz31c Qzd8a Qz352 Qz6c3.
Import Qz1fe4 Qz9d6.
Import Qz1fe5 Qz1fe7.
Import Qz1a3 Qz1fe8 Qz1fed Qz2c72 Qz1dae Qz1ea3 Qz1b28 Qz4ab Qz2e4 Qzeab Qz1c8 Qzdf8 Qz18b7 Qz175c Qz18b4 Qz1e44 Qz1dac Qz6c4 Qz100d Qz31f Qz1f5c.

Theorem prepared_recipient_key input ctxt s0 k prep depth entry lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
ordinary_open_recipients start(lower+1) ->reached Qz1d.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare depth ->memory_globals depth=memory_globals prep ->reached depth_prepare depth deleg_body entry ->
recipient_key_below entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(preparation_returned_open start prep (proj1 M) At)as(o & ls & rt & ev & t & arg & Ro & Enter & Run & Eq & _).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(opened_root_layout input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_ & Fr & Ev & _).
assert(Active:active_child prep ev)by(rewrite Eq;exact Ev).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P At Time Active)as(msg & Message & _).
assert(ActiveDepth:active_child depth ev)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:gas_cell depth ev 112=panSem.Word msg)by(unfold gas_cell;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(delegation_requires_authorizations depth entry ev msg Md ActiveDepth Cells Link Visit)as(te & cnt & Env & Count & Pos).
pose proof(prepared_positive_recipient input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(depth_recipient_seed depth entry ev msg Md ActiveDepth (scalar_frame_access depth ev 112 Md Fr ltac:(lia) eq_refl) Link Visit Words)as Seed.
exact(initialized_recipient_key input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End Qz30fe.

Module Qz30ff.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e63 Qz1e9c Qz1e99 Qz1e61 Qz1e44 Qz1ed7 Qz1ed5 Qz1dac Qz6c4 Qz1e62 Qz1e5f Qz1e9b Qzd6b Qzdf9 Qzd62 Qzf0b Qz1d Qz19d Qz7e Qz100d Qz1247 Qz3 Qz5 Qz1 Qz101c Qz9ec Qz31f.
Open Scope N_scope.

(* One catalog at the reached reader supplies both its runtime rows and the frame for the
   local authorization tables. Only the code reader needs the key-buffer region. *)
Definition reader_catalogs {F}(en:state 64 F):=forall gate g u,
lreach deleg_body en after_set_for gate ->reached after_set_for gate(bodyof g)u ->
(In g account_mark_names \/ g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u (fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).

Lemma reader_catalog_registrations {F}(en:state 64 F):
code en=guest_table ->reader_catalogs en ->gate_reader_inputs en /\account_mark_registration en /\code_mark_registration en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+ intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & _).
unfold has_word in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply layout_query_registration;exact Layout.
+ intros u hp a b At Ptr Pair.
rewrite <-get_code_query_body in At.
destruct(Cats gate (strlit "get_code") u Pre At(or_intror eq_refl))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & Regions).
unfold has_word in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply layout_registered_code_rows;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+ intros g u I At.
destruct(delegation_reader_after_gate en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate & Pre & Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & _).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+ intros u At;destruct(delegation_reader_after_gate en u _ C At(or_intror eq_refl))as(gate & Pre & Sub).
rewrite <-get_code_query_body in Sub.
destruct(Cats gate (strlit "get_code") u Pre Sub(or_intror eq_refl))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & Regions).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.

Import Qz1ed6 Qz1ed2 Qz1ed1 Qz1def Qz1db1 Qzd57 Qz175c Qz1dbe Qz1dc0 Qz1dcc Qz22 Qz17 Qz1a3.
Import finite_map.
End Qz30ff.
